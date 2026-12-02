(in-package #:datalisp)

;;;; -- Knowledge Rules --

(defparameter *rule-premise-limit* 8
  "The maximum premises of one rule.")

(defparameter *rule-step-limit* 8
  "Maximum guards and maximum bindings per rule.")

(defparameter *expression-depth-limit* 6
  "The deepest nesting of one rule expression.")

(defparameter *comparisons*
  (list (list "<" (lambda (order) (< order 0)))
        (list "<=" (lambda (order) (<= order 0)))
        (list ">" (lambda (order) (> order 0)))
        (list ">=" (lambda (order) (>= order 0)))
        (list "=" #'zerop :symmetric-p t)
        (list "/=" (lambda (order) (/= order 0)) :symmetric-p t))
  "The comparison operators a rule guard may use, as (NAME PREDICATE . OPTIONS).

PREDICATE takes the order of the two compared terms: negative, zero or positive.
A :SYMMETRIC-P comparison accepts its operands' types in either direction.")

(-> guard--comparison (t) (option list))
(defun guard--comparison (name)
  "Return the comparison a guard names NAME as (NAME PREDICATE . OPTIONS), or NIL."
  (and (stringp name)
       (assoc name *comparisons* :test #'string=)))


;;;; -- Computations --

(-> expression--days-only (integer) integer)
(defun expression--days-only (seconds)
  "Return whole days in SECONDS, or signal when SECONDS is not whole days."
  (multiple-value-bind (days rest) (floor seconds 86400)
    (unless (zerop rest)
      (datalisp--fail ':evaluation seconds "Dates move only by whole days."))
    days))

(-> expression--date-add (string integer) list)
(defun expression--date-add (date seconds)
  "Return the date term SECONDS of whole days after canonical DATE."
  (list :date (subseq (format-utc-timestamp
                       (+ (date-universal-time date)
                          (* 86400 (expression--days-only seconds))))
                      0 10)))

(-> expression--quantity-in (list string) list)
(defun expression--quantity-in (quantity unit)
  "Return QUANTITY expressed in UNIT of the same dimension."
  (unless (equal (unit-dimension (third quantity)) (unit-dimension unit))
    (datalisp--fail ':evaluation (list quantity unit)
                     "Cannot express ~A in ~A." (term-display quantity) unit))
  (list :quantity
        (/ (* (second quantity) (unit-factor (third quantity)))
           (unit-factor unit))
        unit))

(-> expression--add (t t) t)
(defun expression--add (left right)
  "Add two terms whose types support addition."
  (let ((types (list (term-type-of left) (term-type-of right))))
    (cond
      ((equal types '(:number :number))
       (+ left right))
      ((equal types '(:duration :duration))
       (list :duration (+ (second left) (second right))))
      ((equal types '(:instant :duration))
       (make-instant (+ (instant-time left) (second right))))
      ((equal types '(:duration :instant))
       (expression--add right left))
      ((equal types '(:date :duration))
       (expression--date-add (second left) (second right)))
      ((equal types '(:quantity :quantity))
       (list :quantity (+ (second left) (second (expression--quantity-in right (third left))))
             (third left)))
      (t
       (datalisp--fail ':evaluation types "Cannot add ~(~A~) and ~(~A~)."
                        (first types) (second types))))))

(-> expression--subtract (t t) t)
(defun expression--subtract (left right)
  "Subtract RIGHT from LEFT where their types support subtraction."
  (let ((types (list (term-type-of left) (term-type-of right))))
    (cond
      ((equal types '(:number :number))
       (- left right))
      ((equal types '(:duration :duration))
       (list :duration (- (second left) (second right))))
      ((equal types '(:instant :duration))
       (make-instant (- (instant-time left) (second right))))
      ((equal types '(:instant :instant))
       (list :duration (- (instant-time left) (instant-time right))))
      ((equal types '(:date :duration))
       (expression--date-add (second left) (- (second right))))
      ((equal types '(:date :date))
       (list :duration (- (date-universal-time (second left))
                          (date-universal-time (second right)))))
      ((equal types '(:quantity :quantity))
       (list :quantity (- (second left) (second (expression--quantity-in right (third left))))
             (third left)))
      (t
       (datalisp--fail ':evaluation types "Cannot subtract ~(~A~) from ~(~A~)."
                        (second types) (first types))))))

(-> expression--multiply (t t) t)
(defun expression--multiply (left right)
  "Multiply a number, duration, or quantity by a number."
  (let ((types (list (term-type-of left) (term-type-of right))))
    (cond
      ((equal types '(:number :number))
       (* left right))
      ((equal types '(:duration :number))
       (list :duration (round (* (second left) right))))
      ((equal types '(:number :duration))
       (expression--multiply right left))
      ((equal types '(:quantity :number))
       (list :quantity (* (second left) right) (third left)))
      ((equal types '(:number :quantity))
       (expression--multiply right left))
      (t
       (datalisp--fail ':evaluation types "Cannot multiply ~(~A~) by ~(~A~)."
                        (first types) (second types))))))

(-> expression--divide (t t) t)
(defun expression--divide (left right)
  "Divide numbers, durations, or quantities where the quotient is defined."
  (let ((types (list (term-type-of left) (term-type-of right))))
    (when (case (second types)
            (:number
             (zerop right))
            (:duration
             (zerop (second right)))
            (:quantity
             (zerop (second right))))
      (datalisp--fail ':evaluation right "Division by zero."))
    (cond
      ((equal types '(:number :number))
       (/ left right))
      ((equal types '(:duration :number))
       (list :duration (round (second left) right)))
      ((equal types '(:duration :duration))
       (/ (second left) (second right)))
      ((equal types '(:quantity :number))
       (list :quantity (/ (second left) right) (third left)))
      ((equal types '(:quantity :quantity))
       (/ (second left) (second (expression--quantity-in right (third left)))))
      (t
       (datalisp--fail ':evaluation types "Cannot divide ~(~A~) by ~(~A~)."
                        (first types) (second types))))))

(-> expression--extreme (function t t) t)
(defun expression--extreme (test left right)
  "Return LEFT when TEST holds of its comparison with RIGHT, otherwise RIGHT."
  (if (funcall test (term-compare left right)) left right))

(defparameter *computations*
  (list
   (list "+" #'expression--add
         '(((:number :number) :number) ((:duration :duration) :duration)
           ((:instant :duration) :instant) ((:duration :instant) :instant)
           ((:date :duration) :date) ((:quantity :quantity) :quantity)))
   (list "-" #'expression--subtract
         '(((:number :number) :number) ((:duration :duration) :duration)
           ((:instant :duration) :instant) ((:instant :instant) :duration)
           ((:date :duration) :date) ((:date :date) :duration)
           ((:quantity :quantity) :quantity)))
   (list "*" #'expression--multiply
         '(((:number :number) :number) ((:duration :number) :duration)
           ((:number :duration) :duration) ((:quantity :number) :quantity)
           ((:number :quantity) :quantity)))
   (list "/" #'expression--divide
         '(((:number :number) :number) ((:duration :number) :duration)
           ((:duration :duration) :number) ((:quantity :number) :quantity)
           ((:quantity :quantity) :number)))
   (list "min" (lambda (left right) (expression--extreme (lambda (order) (<= order 0)) left right))
         :same)
   (list "max" (lambda (left right) (expression--extreme (lambda (order) (>= order 0)) left right))
         :same)
   (list "abs" (lambda (value)
                 (case (term-type-of value)
                   (:number
                    (abs value))
                   (:duration
                    (list :duration (abs (second value))))
                   (:quantity
                    (list :quantity (abs (second value)) (third value)))
                   (otherwise
                    (datalisp--fail ':evaluation value "Cannot take abs of ~S."
                                     value))))
         '(((:number) :number) ((:duration) :duration) ((:quantity) :quantity)))
   (list "date" (lambda (instant)
                  (list :date (subseq (second instant) 0 10)))
         '(((:instant) :date)))
   (list "start-of-day" (lambda (date)
                          (make-instant (date-universal-time (second date))))
         '(((:date) :instant)))
   (list "weekday" (lambda (date)
                     (1+ (nth-value 6 (decode-universal-time
                                       (date-universal-time (second date)) 0))))
         '(((:date) :number)))
   (list "days" (lambda (count) (list :duration (round (* count 86400))))
         '(((:number) :duration)))
   (list "hours" (lambda (count) (list :duration (round (* count 3600))))
         '(((:number) :duration)))
   (list "minutes" (lambda (count) (list :duration (round (* count 60))))
         '(((:number) :duration)))
   (list "in-unit" (lambda (quantity unit) (expression--quantity-in quantity unit))
         '(((:quantity :string) :quantity))))
  "Pure rule computations as (NAME FUNCTION SIGNATURES).

SIGNATURES lists ((ARGUMENT-TYPES) RESULT-TYPE) alternatives; :SAME accepts two
arguments of one comparable type and returns that type. Weekday counts Monday
as 1.")

(-> expression--computation (string) (option list))
(defun expression--computation (name)
  "Return the registered computation NAME as (NAME FUNCTION SIGNATURES), or NIL."
  (assoc name *computations* :test #'string=))


;;;; -- Expressions --

(-> expression-call-p (t) boolean)
(defun expression-call-p (expression)
  "Return true when EXPRESSION is a computation call such as (\"-\" \"?a\" \"?b\")."
  (and (consp expression) (stringp (first expression)) t))

(-> expression-variables (t) list)
(defun expression-variables (expression)
  "Return the distinct variables EXPRESSION reads."
  (cond
    ((variable-p expression)
     (list expression))
    ((expression-call-p expression)
     (remove-duplicates (mapcan #'expression-variables (rest expression))
                        :test #'string=))
    (t
     nil)))

(-> expression-from-input (t &optional integer) t)
(defun expression-from-input (value &optional (depth 0))
  "Return the rule expression VALUE as written by a model or person.

A string is a variable when it starts with ?, a duration, instant, or date when
it parses as one, and otherwise text. An array starting with a computation name
is a call. An object with one of instant, date, duration, number, or a
magnitude and unit is a typed literal."
  (when (> depth *expression-depth-limit*)
    (datalisp--fail ':invalid-rule value "Rule expressions nest at most ~D levels."
                     *expression-depth-limit*))
  (cond
    ((variable-p value)
     value)
    ((and (stringp value) (plusp (length value)) (char= (char value 0) #\?))
     (datalisp--fail ':invalid-rule value
                      "Variable ~S must be ? followed by lowercase letters, digits, or hyphens."
                      value))
    ((and (stringp value) (parse-duration value)
          (plusp (length value)) (find (char value 0) "P-"))
     (list :duration (parse-duration value)))
    ((and (stringp value) (parse-instant value))
     (make-instant (parse-instant value)))
    ((and (stringp value) (parse-date value))
     (list :date value))
    ((or (stringp value) (rationalp value) (member value '(:true :false)))
     value)
    ((floatp value)
     (rationalize value))
    ((hash-table-p value)
     (let ((keys (loop for key being the hash-keys of value collect key)))
       (cond
         ((equal (sort (copy-list keys) #'string<) '("magnitude" "unit"))
          (term-from-input value ':quantity))
         ((and (= (length keys) 1)
               (member (first keys) '("instant" "date" "duration" "number")
                       :test #'string=))
          (term-from-input (gethash (first keys) value)
                                     (intern (string-upcase (first keys)) :keyword)))
         (t
          (datalisp--fail ':invalid-rule keys "Unrecognized typed literal ~{~A~^, ~}." keys)))))
    ((and (or (vectorp value) (consp value)) (not (term-p value)))
     (let ((items (coerce value 'list)))
       (unless (and items (stringp (first items)) (expression--computation (first items)))
         (datalisp--fail ':invalid-rule value
                          "A computation starts with one of ~{~A~^, ~}."
                          (mapcar #'first *computations*)))
       (cons (first items)
             (mapcar (lambda (item) (expression-from-input item (1+ depth)))
                     (rest items)))))
    ((term-p value)
     value)
    (t
     (datalisp--fail ':invalid-rule value "Unrecognized rule expression ~S." value))))

(-> evaluate-expression (t hash-table) t)
(defun evaluate-expression (expression environment)
  "Return the term EXPRESSION computes with variable bindings in ENVIRONMENT.

Signal DATALISP-ERROR with code :EVALUATION when a computation is undefined
for its values, such as a division by zero."
  (cond
    ((variable-p expression)
     (multiple-value-bind (value present-p) (gethash expression environment)
       (unless present-p
         (datalisp--fail ':evaluation expression "Variable ~A is unbound." expression))
       value))
    ((expression-call-p expression)
     (let ((entry (expression--computation (first expression))))
       (apply (second entry)
              (mapcar (lambda (argument)
                        (evaluate-expression argument environment))
                      (rest expression)))))
    (t
     expression)))

(-> guard-holds-p (list hash-table) boolean)
(defun guard-holds-p (guard environment)
  "Return true when comparison GUARD holds for the values in ENVIRONMENT."
  (let ((comparison (or (guard--comparison (first guard))
                        (datalisp--fail ':evaluation guard
                                         "~S is not a comparison." (first guard)))))
    (and (funcall (second comparison)
                  (term-compare
                   (evaluate-expression (second guard) environment)
                   (evaluate-expression (third guard) environment)))
         t)))


;;;; -- Static Types --

(-> expression--type (t hash-table) keyword)
(defun expression--type (expression types)
  "Return the static type of EXPRESSION given variable TYPES, or signal correctively."
  (cond
    ((variable-p expression)
     (or (gethash expression types)
         (datalisp--fail ':invalid-rule expression
                          "Variable ~A is used before a premise or binding gives it a value."
                          expression)))
    ((expression-call-p expression)
     (let* ((entry          (expression--computation (first expression)))
            (argument-types (mapcar (lambda (argument)
                                      (expression--type argument types))
                                    (rest expression)))
            (signatures     (third entry)))
       (or (if (eq signatures :same)
               (and (= (length argument-types) 2)
                    (eq (first argument-types) (second argument-types))
                    (first argument-types))
               (second (find argument-types signatures :key #'first :test #'equal)))
           (datalisp--fail ':invalid-rule expression
                            "~A does not accept ~{~(~A~)~^, ~}."
                            (first expression) argument-types))))
    (t
     (let ((type (term-type-of expression)))
       (or type
           (datalisp--fail ':invalid-rule expression "~S is not a value." expression))))))

(-> term-types-compatible-p (keyword keyword) boolean)
(defun term-types-compatible-p (actual expected)
  "Return true when a value of type ACTUAL may fill a slot of type EXPECTED."
  (and (or (eq actual expected)
           (and (eq expected ':entity) (eq actual ':string))
           (and (eq expected ':string) (eq actual ':entity)))
       t))


;;;; -- Rule Validation --

(-> rule-name-p (t) boolean)
(defun rule-name-p (value)
  "Return true when VALUE names a rule: lowercase letters, digits, hyphens, dots."
  (and (stringp value)
       (<= 1 (length value) 80)
       (lower-case-p (char value 0))
       (every (lambda (character)
                (or (lower-case-p character) (digit-char-p character)
                    (find character "-.")))
              value)
       t))

(-> rule-premise-atom (list) list)
(defun rule-premise-atom (premise)
  "Return PREMISE's pattern without its negation."
  (if (negation-p premise) (second premise) premise))

(-> pattern-variables (list) list)
(defun pattern-variables (pattern)
  "Return the variables in PATTERN, including in negated patterns."
  (remove-if-not #'variable-p (rest (rule-premise-atom pattern))))

(-> rule-premise-predicates (list) list)
(defun rule-premise-predicates (rule)
  "Return the predicates RULE's premises read."
  (remove-duplicates (mapcar (lambda (premise)
                               (first (rule-premise-atom premise)))
                             (getf (rest rule) :premises))
                     :test #'string=))

(-> rule-conclusion-predicate (list) string)
(defun rule-conclusion-predicate (rule)
  "Return the predicate RULE concludes."
  (first (rule-premise-atom (getf (rest rule) :conclusion))))

(-> parse-pattern (t function &key (:negatable boolean)) list)
(defun parse-pattern (value schema-function &key negatable)
  "Return a canonical pattern from VALUE, reading literals by the predicate's schema.

VALUE is (PREDICATE ARGUMENT...) or, when NEGATABLE, (:not PATTERN)."
  (let ((items (and (or (consp value) (vectorp value)) (coerce value 'list))))
    (cond
      ((and negatable (member (first items) '(:not "not") :test #'equal))
       (list :not (parse-pattern (second items) schema-function)))
      ((and items (stringp (first items)))
       (let ((schema (funcall schema-function (first items))))
         (unless schema
           (datalisp--fail ':unknown-predicate (first items)
                            "Define predicate ~A before using it in a pattern." (first items)))
         (unless (= (length (rest items)) (length (schema-arguments schema)))
           (datalisp--fail ':invalid-rule (first items)
                            "~A takes ~D arguments." (first items)
                            (length (schema-arguments schema))))
         (cons (first items)
               (mapcar (lambda (item argument)
                         (if (variable-p item)
                             item
                             (proposition--argument-term schema item argument)))
                       (rest items)
                       (schema-arguments schema)))))
      (t
       (datalisp--fail ':invalid-rule value
                        "A pattern is a predicate name followed by its arguments.")))))

(-> check-pattern-types (list function hash-table &key (:binding boolean)) null)
(defun check-pattern-types (pattern schema-function types &key binding)
  "Check PATTERN's variables against its schema, recording new ones when BINDING."
  (let ((schema (funcall schema-function (first pattern))))
    (loop for item in (rest pattern)
          for argument in (schema-arguments schema)
          for expected = (getf argument :type)
          when (variable-p item)
            do (let ((known (gethash item types)))
                 (cond
                   ((and known (not (term-types-compatible-p known expected)))
                    (datalisp--fail ':invalid-rule item
                                     "~A is ~(~A~) but argument ~A of ~A needs ~(~A~)."
                                     item known (getf argument :name) (first pattern) expected))
                   ((and (null known) (not binding))
                    (datalisp--fail ':invalid-rule item
                                     "~A must be bound by a positive premise or binding first."
                                     item))
                   ((null known)
                    (setf (gethash item types) expected))))))
  nil)

(-> make-rule
    (&key (:id string) (:premises sequence) (:guards sequence) (:bindings sequence)
          (:conclusion t) (:description (option string)) (:schema-function function))
    list)
(defun make-rule
    (&key id premises guards bindings conclusion description schema-function)
  "Return a validated, type-checked rule built from input forms.

SCHEMA-FUNCTION maps a predicate name to its visible schema or NIL. Signal
DATALISP-ERROR with a corrective message when the rule is not range
restricted, not well typed, or exceeds its bounds."
  (unless (rule-name-p id)
    (datalisp--fail ':invalid-rule id
                     "Rule names are lowercase letters, digits, hyphens, and dots."))
  (let* ((premises (coerce premises 'list))
         (guards   (coerce guards 'list))
         (bindings (coerce bindings 'list))
         (types    (make-hash-table :test #'equal)))
    (unless (<= 1 (length premises) *rule-premise-limit*)
      (datalisp--fail ':invalid-rule id "A rule needs 1 to ~D premises."
                       *rule-premise-limit*))
    (unless (and (<= (length guards) *rule-step-limit*)
                 (<= (length bindings) *rule-step-limit*))
      (datalisp--fail ':invalid-rule id "A rule has at most ~D guards and ~D bindings."
                       *rule-step-limit* *rule-step-limit*))
    (let* ((patterns (mapcar (lambda (premise)
                               (parse-pattern premise schema-function
                                                              :negatable t))
                             premises))
           (positive (remove-if #'negation-p patterns)))
      (unless positive
        (datalisp--fail ':invalid-rule id "A rule needs at least one positive premise."))
      (dolist (pattern positive)
        (check-pattern-types pattern schema-function types :binding t))
      (dolist (pattern (remove-if-not #'negation-p patterns))
        (check-pattern-types (second pattern) schema-function types))
      (let ((normalized-guards
              (mapcar
               (lambda (guard)
                 (let ((items (and (or (proper-list-p guard) (vectorp guard))
                                   (coerce guard 'list))))
                   (unless (and (= (length items) 3)
                                (guard--comparison (first items)))
                     (datalisp--fail ':invalid-rule guard
                                      "A guard is a comparison (~{~A~^ ~}) of two expressions."
                                      (mapcar #'first *comparisons*)))
                   (let ((left  (expression-from-input (second items)))
                         (right (expression-from-input (third items))))
                     (list (first items) left right))))
               guards))
            (normalized-bindings
              (mapcar
               (lambda (binding)
                 (let ((items (and (or (proper-list-p binding) (vectorp binding))
                                   (coerce binding 'list))))
                   (unless (and (= (length items) 2) (variable-p (first items)))
                     (datalisp--fail ':invalid-rule binding
                                      "A binding is a new variable and the expression computing it."))
                   (when (gethash (first items) types)
                     (datalisp--fail ':invalid-rule (first items)
                                      "~A is already bound." (first items)))
                   (let ((expression (expression-from-input (second items))))
                     (setf (gethash (first items) types)
                           (expression--type expression types))
                     (list (first items) expression))))
               bindings)))
        (dolist (guard normalized-guards)
          (let ((left  (expression--type (second guard) types))
                (right (expression--type (third guard) types)))
            (unless (or (term-types-compatible-p left right)
                        (and (getf (rest (rest (guard--comparison (first guard)))) :symmetric-p)
                             (term-types-compatible-p right left)))
              (datalisp--fail ':invalid-rule guard
                               "Cannot compare ~(~A~) with ~(~A~)." left right))))
        (let ((conclusion-pattern
                (parse-pattern conclusion schema-function :negatable t)))
          (check-pattern-types (rule-premise-atom conclusion-pattern)
                                          schema-function types)
          (when (find (first (rule-premise-atom conclusion-pattern))
                      (mapcar (lambda (pattern) (first (rule-premise-atom pattern)))
                              patterns)
                      :test #'string=)
            (datalisp--fail ':rule-cycle id
                             "A rule cannot conclude a predicate it reads."))
          (list :rule
                :id id
                :premises    patterns
                :guards      normalized-guards
                :bindings    normalized-bindings
                :conclusion  conclusion-pattern
                :description description))))))

(-> rule-p (t) boolean)
(defun rule-p (rule)
  "Return true when RULE has the structure of a validated rule record."
  (and (consp rule)
       (eq (first rule) :rule)
       (plist-schema-p (rest rule) :keyword-keys-p nil :allow-duplicate-keys t)
       (rule-name-p (getf (rest rule) :id))
       (proper-list-p (getf (rest rule) :premises))
       (getf (rest rule) :premises)
       (proper-list-p (getf (rest rule) :guards))
       (proper-list-p (getf (rest rule) :bindings))
       (consp (getf (rest rule) :conclusion))
       t))

(-> rules-acyclic-p (list) boolean)
(defun rules-acyclic-p (rules)
  "Return true when no predicate depends on itself through RULES."
  (handler-case
      (progn
        (serapeum:toposort
         (loop for rule in rules
               for conclusion = (rule-conclusion-predicate rule)
               append (loop for premise in (rule-premise-predicates rule)
                            collect (list premise conclusion)))
         :test #'equal)
        t)
    (serapeum:inconsistent-graph ()
      nil)))
