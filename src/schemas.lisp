(in-package #:datalisp)

;;;; -- Predicate Schemas and Propositions --

(defparameter *argument-limit* 8
  "The maximum arguments of one predicate.")

(defparameter *schema-text-limit* 400
  "The maximum characters of a schema template or description.")

;;;; -- Names and Identifiers --

(-> predicate-name-p (t) boolean)
(defun predicate-name-p (value)
  "Return true when VALUE is a qualified predicate name such as event.start.

Names are lowercase dotted segments of letters, digits, and hyphens, each
starting with a letter, with at least two segments."
  (and (stringp value)
       (<= 3 (length value) 80)
       (let ((segments (uiop:split-string value :separator '(#\.))))
         (and (>= (length segments) 2)
              (every (lambda (segment)
                       (and (plusp (length segment))
                            (lower-case-p (char segment 0))
                            (every (lambda (character)
                                     (or (lower-case-p character)
                                         (digit-char-p character)
                                         (char= character #\-)))
                                   segment)))
                     segments)))
       t))

(-> argument-name-p (t) boolean)
(defun argument-name-p (value)
  "Return true when VALUE names a schema argument: lowercase letters, digits, hyphens."
  (and (stringp value)
       (<= 1 (length value) 40)
       (lower-case-p (char value 0))
       (every (lambda (character)
                (or (lower-case-p character)
                    (digit-char-p character)
                    (char= character #\-)))
              value)
       t))

;;;; -- Schemas --

(-> schema-predicate (list) string)
(defun schema-predicate (schema)
  "Return SCHEMA's qualified predicate name."
  (getf (rest schema) :predicate))

(-> schema-arguments (list) list)
(defun schema-arguments (schema)
  "Return SCHEMA's argument plists in order."
  (getf (rest schema) :arguments))

(-> schema-key (list) list)
(defun schema-key (schema)
  "Return SCHEMA's identifying argument positions, empty for a plain relation."
  (getf (rest schema) :key))

(-> schema-argument-types (list) list)
(defun schema-argument-types (schema)
  "Return SCHEMA's argument types in order."
  (mapcar (lambda (argument) (getf argument :type))
          (schema-arguments schema)))

(-> schema--argument-p (t) boolean)
(defun schema--argument-p (argument)
  "Return true when ARGUMENT is one valid schema argument plist."
  (and (plist-schema-p argument :keyword-keys-p nil :allow-duplicate-keys t)
       (argument-name-p (getf argument :name))
       (typep (getf argument :type) 'term-type)
       (let ((unit (getf argument :unit)))
         (or (null unit)
             (and (eq (getf argument :type) ':quantity)
                  (unit-dimension unit))))
       t))

(-> schema-p (t) boolean)
(defun schema-p (schema)
  "Return true when SCHEMA is one complete portable predicate schema record."
  (and (consp schema)
       (eq (first schema) :schema)
       (plist-schema-p (rest schema) :keyword-keys-p nil :allow-duplicate-keys t)
       (let* ((properties  (rest schema))
              (arguments   (getf properties :arguments))
              (key         (getf properties :key))
              (template    (getf properties :template))
              (description (getf properties :description)))
         (and (predicate-name-p (getf properties :predicate))
              (proper-list-p arguments)
              (<= 1 (length arguments) *argument-limit*)
              (every #'schema--argument-p arguments)
              (= (length arguments)
                 (length (remove-duplicates
                          (mapcar (lambda (argument) (getf argument :name)) arguments)
                          :test #'string=)))
              (proper-list-p key)
              (< (length key) (length arguments))
              (every (lambda (position)
                       (and (integerp position) (< -1 position (length arguments))))
                     key)
              (= (length key) (length (remove-duplicates key)))
              (or (null template)
                  (and (stringp template) (<= (length template) *schema-text-limit*)))
              (or (null description)
                  (and (stringp description)
                       (<= (length description) *schema-text-limit*)))))
       t))

(-> make-schema
    (&key (:predicate string) (:arguments list) (:key list)
          (:template (option string)) (:description (option string)))
    list)
(defun make-schema (&key predicate arguments key template description)
  "Return a validated schema record, or signal DATALISP-ERROR correctively.

ARGUMENTS are plists of :NAME, :TYPE, and for a quantity optionally :UNIT,
requiring values convertible to that unit. KEY lists the argument names or positions identifying the subject;
supported claims that agree on them and differ elsewhere conflict."
  (let* ((positions
           (mapcar (lambda (entry)
                     (if (integerp entry)
                         entry
                         (or (position entry arguments
                                       :key  (lambda (argument) (getf argument :name))
                                       :test #'equal)
                             (datalisp--fail ':invalid-schema entry
                                              "Key argument ~S is not an argument of ~A."
                                              entry predicate))))
                   key))
         (schema (list :schema
                       :predicate predicate
                       :arguments   (mapcar (lambda (argument)
                                              (append (list :name (getf argument :name)
                                                            :type (getf argument :type))
                                                      (when (getf argument :unit)
                                                        (list :unit
                                                              (getf argument :unit)))))
                                            arguments)
                       :key         positions
                       :template    template
                       :description description)))
    (unless (predicate-name-p predicate)
      (datalisp--fail ':invalid-schema predicate
                       "Predicate ~S must be lowercase dotted segments such as event.start."
                       predicate))
    (unless (schema-p schema)
      (datalisp--fail ':invalid-schema predicate
                       "Schema ~A needs 1 to ~D uniquely named arguments of types entity, string, number, boolean, instant, date, duration, or quantity, and a key naming fewer than all of them."
                       predicate *argument-limit*))
    schema))


;;;; -- Propositions --

(-> variable-p (t) boolean)
(defun variable-p (value)
  "Return true when VALUE is a rule variable such as ?event."
  (and (stringp value)
       (> (length value) 1)
       (char= (char value 0) #\?)
       (argument-name-p (subseq value 1))
       t))

(-> negation-p (t) boolean)
(defun negation-p (proposition)
  "Return true when PROPOSITION is an explicit negation."
  (and (consp proposition) (eq (first proposition) :not) t))

(-> proposition-atom (list) list)
(defun proposition-atom (proposition)
  "Return PROPOSITION without its negation."
  (if (negation-p proposition) (second proposition) proposition))

(-> proposition-predicate (list) string)
(defun proposition-predicate (proposition)
  "Return the predicate name of PROPOSITION or of the atom it negates."
  (first (proposition-atom proposition)))

(-> proposition-arguments (list) list)
(defun proposition-arguments (proposition)
  "Return the argument terms of PROPOSITION or of the atom it negates."
  (rest (proposition-atom proposition)))

(-> proposition-valid-p (t list) boolean)
(defun proposition-valid-p (proposition schema)
  "Return true when PROPOSITION is a canonical, ground application of SCHEMA."
  (let ((atom (and (proper-list-p proposition)
                   (if (negation-p proposition)
                       (and (= (length proposition) 2) (second proposition))
                       proposition))))
    (and (proper-list-p atom)
         (equal (first atom) (schema-predicate schema))
         (= (length (rest atom)) (length (schema-arguments schema)))
         (every (lambda (term argument)
                  (and (term-matches-type-p term (getf argument :type))
                       (not (variable-p term))
                       (or (null (getf argument :unit))
                           (equal (unit-dimension (third term))
                                  (unit-dimension (getf argument :unit))))))
                (rest atom)
                (schema-arguments schema))
         t)))

(-> proposition--argument-term (list t list) t)
(defun proposition--argument-term (schema input argument)
  "Return INPUT read as schema ARGUMENT, naming the argument in any error."
  (handler-case (term-from-input input (getf argument :type))
    (datalisp-error (condition)
      (datalisp--fail (datalisp-error-code condition) input
                       "Argument ~A of ~A: ~A"
                       (getf argument :name)
                       (schema-predicate schema)
                       (datalisp-error-message condition)))))

(-> make-proposition (list list &key (:negated boolean)) list)
(defun make-proposition (schema inputs &key negated)
  "Return the canonical proposition applying SCHEMA to input values INPUTS.

INPUTS are written as people and models write them, and are read by each
argument's type. NEGATED makes an explicit negation."
  (let ((arguments (schema-arguments schema)))
    (unless (and (proper-list-p inputs) (= (length inputs) (length arguments)))
      (datalisp--fail ':invalid-claim (schema-predicate schema)
                       "~A takes ~D arguments: ~{~A~^, ~}."
                       (schema-predicate schema)
                       (length arguments)
                       (mapcar (lambda (argument)
                                 (format nil "~A (~(~A~))"
                                         (getf argument :name) (getf argument :type)))
                               arguments)))
    (let* ((atom        (cons (schema-predicate schema)
                              (mapcar (lambda (input argument)
                                        (let ((term (proposition--argument-term
                                                     schema input argument)))
                                          (when (variable-p term)
                                            (datalisp--fail ':invalid-claim term
                                                             "Claim arguments cannot be rule variables such as ~A."
                                                             term))
                                          term))
                                      inputs arguments)))
           (proposition (if negated (list :not atom) atom)))
      (unless (proposition-valid-p proposition schema)
        (datalisp--fail ':invalid-claim (schema-predicate schema)
                         "Arguments of ~A do not match its schema."
                         (schema-predicate schema)))
      proposition)))

(-> proposition-key (list list) (option list))
(defun proposition-key (proposition schema)
  "Return the conflict key of positive PROPOSITION under SCHEMA, or NIL.

Two supported claims with equal keys and different values conflict."
  (let ((key (schema-key schema)))
    (when (and key (not (negation-p proposition)))
      (cons (proposition-predicate proposition)
            (mapcar (lambda (position)
                      (nth position (proposition-arguments proposition)))
                    key)))))

(-> propositions-equal-p (list list) boolean)
(defun propositions-equal-p (left right)
  "Return true when LEFT and RIGHT state the same thing, comparing values."
  (and (eq (negation-p left) (negation-p right))
       (equal (proposition-predicate left)
              (proposition-predicate right))
       (= (length (proposition-arguments left))
          (length (proposition-arguments right)))
       (every #'term=
              (proposition-arguments left)
              (proposition-arguments right))
       t))

;;;; -- Presentation --

(-> proposition-display (list (option list)) string)
(defun proposition-display (proposition schema)
  "Return PROPOSITION as a sentence using SCHEMA's template when it has one."
  (let* ((arguments (proposition-arguments proposition))
         (template  (and schema (getf (rest schema) :template)))
         (text
           (if template
               (let ((result template))
                 (loop for argument in (schema-arguments schema)
                       for term in arguments
                       do (setf result
                                (uiop:frob-substrings
                                 result
                                 (list (format nil "{~A}" (getf argument :name)))
                                 (term-display term))))
                 result)
               (format nil "~A(~{~A~^, ~})"
                       (proposition-predicate proposition)
                       (mapcar #'term-display arguments)))))
    (if (negation-p proposition)
        (format nil "not: ~A" text)
        text)))
