(in-package #:datalisp)

(defvar *test-checks* 0)

(defun test-assert (value description)
  "Signal an error described by DESCRIPTION if VALUE is false."
  (unless value (error "~A" description))
  (incf *test-checks*)
  nil)

(-> test-error-code (function) (option keyword))
(defun test-error-code (function)
  "Return the DATALISP-ERROR code FUNCTION signals, or NIL when it returns."
  (handler-case
      (progn
        (funcall function)
        nil)
    (datalisp-error (condition)
      (datalisp-error-code condition))))

(-> test-terms () null)
(defun test-terms ()
  "Test term parsing, canonical forms, comparison, and presentation."
  (dolist (case '(("2026-10-22T13:00:00Z" :instant (:instant "2026-10-22T13:00:00Z"))
                  ("2026-10-22T15:00+02:00" :instant (:instant "2026-10-22T13:00:00Z"))
                  ("2026-10-22T07:30:15.250-0530" :instant (:instant "2026-10-22T13:00:15Z"))
                  ("2026-10-22" :date (:date "2026-10-22"))
                  ("PT30M" :duration (:duration 1800))
                  ("P1DT2H" :duration (:duration 93600))
                  ("-PT5M" :duration (:duration -300))
                  (90 :duration (:duration 90))
                  ("2.5" :number 5/2)
                  (7 :number 7)
                  ("true" :boolean :true)
                  ("event-42" :entity "event-42")
                  (("30" "km") :quantity :invalid)
                  ((30 "km") :quantity (:quantity 30 "km"))
                  ((12 "EUR") :quantity (:quantity 12 "EUR"))))
    (destructuring-bind (input type expected) case
      (test-assert (if (eq expected :invalid)
                       (eq (test-error-code
                            (lambda () (term-from-input input type)))
                           ':invalid-term)
                       (equal (term-from-input input type) expected))
                   (format nil "~S as ~A reads as ~S" input type expected))))
  (dolist (case '(("2026-10-22T13:00" :instant)
                  ("2026-02-30" :date)
                  ("P1M" :duration)
                  ("PT" :duration)
                  ("2;note" :number)
                  ("" :entity)
                  ((3 "furlongs") :quantity)
                  ("maybe" :boolean)))
    (destructuring-bind (input type) case
      (test-assert (eq (test-error-code
                        (lambda () (term-from-input input type)))
                       ':invalid-term)
                   (format nil "~S is rejected as ~A" input type))))
  (test-assert (and (= (term-compare '(:quantity 1 "km") '(:quantity 999 "m")) 1)
                    (term= '(:quantity 1 "km") '(:quantity 1000 "m"))
                    (= (term-compare '(:instant "2026-10-22T13:00:00Z")
                                               '(:instant "2026-10-22T14:00:00Z"))
                       -1)
                    (= (term-compare '(:duration 60) '(:duration 60)) 0))
               "terms compare within their class, converting units")
  (test-assert (eq (test-error-code
                    (lambda ()
                      (term-compare '(:quantity 1 "km") '(:quantity 1 "kg"))))
                   ':incomparable)
               "different dimensions do not compare")
  (test-assert (not (term= '(:quantity 1 "EUR") '(:quantity 1 "USD")))
               "different currencies are different values")
  (test-assert (equal (mapcar #'term-display
                              '((:instant "2026-10-22T13:00:00Z") (:duration 5430)
                                (:quantity 5/2 "km") 1/3 :false))
                      '("2026-10-22 13:00 UTC" "1h 30m 30s" "2.5 km" "0.333333" "false"))
               "terms display compactly for people")
  (test-assert (and (term-p '(:instant "2026-10-22T13:00:00Z"))
                    (not (term-p '(:instant "2026-10-22T15:00:00+02:00")))
                    (not (term-p '(:duration 1.5)))
                    (not (term-p '(:quantity 3 "furlongs"))))
               "only canonical forms are terms")
  nil)

(-> knowledge-tests--event-schema () list)
(defun knowledge-tests--event-schema ()
  "Return a schema keyed by its event, so one event has one start."
  (make-schema :predicate "event.start"
                         :arguments '((:name "event" :type :entity)
                                      (:name "time" :type :instant))
                         :key       '("event")
                         :template  "{event} starts at {time}"))

(-> test-schemas () null)
(defun test-schemas ()
  "Test schemas, canonical propositions, and conflict keys."
  (let* ((schema (knowledge-tests--event-schema))
         (start  (make-proposition
                  schema '("review" "2026-10-22T15:00+02:00")))
         (same   (make-proposition
                  schema '("review" "2026-10-22T13:00:00Z")))
         (later  (make-proposition
                  schema '("review" "2026-10-22T14:00:00Z")))
         (denied (make-proposition
                  schema '("review" "2026-10-22T13:00:00Z") :negated t)))
    (test-assert (and (equal start same)
                      (equal start '("event.start" "review" (:instant "2026-10-22T13:00:00Z"))))
                 "propositions are canonical whatever the input zone")
    (test-assert (and (equal (proposition-key start schema)
                             (proposition-key later schema))
                      (not (propositions-equal-p start later))
                      (null (proposition-key denied schema)))
                 "claims keyed by the same event with other times conflict")
    (test-assert (equal (list (proposition-display start schema)
                              (proposition-display denied nil))
                        '("review starts at 2026-10-22 13:00 UTC"
                          "not: event.start(review, 2026-10-22 13:00 UTC)"))
                 "propositions read as sentences through their template")
    (dolist (case (list (list "a wrong arity"
                              (lambda () (make-proposition schema '("review"))))
                        (list "a rule variable"
                              (lambda () (make-proposition
                                          schema '("?event" "2026-10-22T13:00:00Z"))))))
      (test-assert (eq (test-error-code (second case)) ':invalid-claim)
                   (format nil "~A is not a claim" (first case))))
    (test-assert (handler-case (progn (make-proposition schema '("review" "1pm")) nil)
                   (datalisp-error (condition)
                     (and (eq (datalisp-error-code condition) ':invalid-term)
                          (search "Argument time of event.start"
                                  (datalisp-error-message condition))
                          t)))
                 "a mistyped argument names the argument it belongs to")
    (dolist (case (list (list "an unqualified predicate"
                              (lambda () (make-schema
                                          :predicate "start"
                                          :arguments '((:name "x" :type :entity)))))
                        (list "an unknown type"
                              (lambda () (make-schema
                                          :predicate "a.b"
                                          :arguments '((:name "x" :type :colour)))))
                        (list "a duplicate argument"
                              (lambda () (make-schema
                                          :predicate "a.b"
                                          :arguments '((:name "x" :type :entity)
                                                       (:name "x" :type :number)))))
                        (list "a key naming no argument"
                              (lambda () (make-schema
                                          :predicate "a.b"
                                          :arguments '((:name "x" :type :entity)
                                                       (:name "y" :type :number))
                                          :key       '("z"))))
                        (list "a unit on a number"
                              (lambda () (make-schema
                                          :predicate "a.b"
                                          :arguments '((:name "x" :type :number :unit "km")))))))
      (test-assert (eq (test-error-code (second case)) ':invalid-schema)
                   (format nil "~A is not a schema" (first case))))
    (let ((distance (make-schema
                     :predicate "route.distance"
                     :arguments '((:name "route" :type :entity)
                                  (:name "length" :type :quantity :unit "km")))))
      (test-assert (and (make-proposition distance '("r1" (12 "mi")))
                        (eq (test-error-code
                             (lambda ()
                               (make-proposition distance '("r1" (12 "kg")))))
                            ':invalid-claim))
                   "a quantity argument accepts only units of its dimension")))
  nil)
(-> test-rule-validation () null)
(defun test-rule-validation ()
  "Test that rules are range restricted, well typed, bounded, and acyclic."
  (let* ((definitions '(("event.start" :instant) ("event.travel" :duration)
                        ("event.buffer" :duration) ("event.departure" :instant) ("event.cancelled" nil)))
         (schemas (lambda (predicate)
                    (when-let ((entry (assoc predicate definitions :test #'string=)))
                      (make-schema :predicate predicate
                                   :arguments (append '((:name "event" :type :entity))
                                                      (when (second entry)
                                                         (list (list :name "value" :type (second entry))))))))))
    (test-assert (rule-p (make-rule :id "departure" :schema-function schemas
                                   :premises '(("event.start" "?event" "?start")
                                               ("event.travel" "?event" "?travel")
                                               ("event.buffer" "?event" "?buffer")
                                               (:not ("event.cancelled" "?event")))
                                   :bindings '(("?leave" ("-" "?start" ("+" "?travel" "?buffer"))))
                                   :conclusion '("event.departure" "?event" "?leave")))
                 "the departure rule is valid")
      (dolist (case
               `(("an unbound conclusion variable"
                  :invalid-rule
                  (:premises   (("event.start" "?event" "?start"))
                   :conclusion ("event.departure" "?event" "?leave")))
                 ("a computation on the wrong types"
                  :invalid-rule
                  (:premises   (("event.start" "?event" "?start"))
                   :bindings   (("?leave" ("-" "?start" 5)))
                   :conclusion ("event.departure" "?event" "?leave")))
                 ("an unknown computation"
                  :invalid-rule
                  (:premises   (("event.start" "?event" "?start"))
                   :bindings   (("?leave" ("later" "?start")))
                   :conclusion ("event.departure" "?event" "?leave")))
                 ("a negation of an unbound variable"
                  :invalid-rule
                  (:premises   (("event.start" "?event" "?start")
                                (:not ("event.cancelled" "?other")))
                   :conclusion ("event.departure" "?event" "?start")))
                 ("a guard across types"
                  :invalid-rule
                  (:premises   (("event.start" "?event" "?start")
                                ("event.travel" "?event" "?travel"))
                   :guards     (("<" "?start" "?travel"))
                   :conclusion ("event.departure" "?event" "?start")))
                 ("a conclusion of a premise predicate"
                  :rule-cycle
                  (:premises   (("event.start" "?event" "?start"))
                   :conclusion ("event.start" "?event" "?start")))
                 ("an undefined predicate"
                  :unknown-predicate
                  (:premises   (("event.room" "?event" "?room"))
                   :conclusion ("event.departure" "?event" "?room")))
                 ("a literal of the wrong type"
                  :invalid-term
                  (:premises   (("event.start" "review" "one o'clock"))
                   :conclusion ("event.departure" "review" "2026-10-22T12:00:00Z")))))
        (destructuring-bind (label code fields) case
          (test-assert (eq (test-error-code
                            (lambda ()
                              (apply #'make-rule :id "r" :schema-function schemas
                                     fields)))
                           code)
                     (format nil "~A is refused as ~(~A~)" label code)))))
  nil)

(-> test-rule-computations () null)
(defun test-rule-computations ()
  "Test rule computations and guards over typed values."
  (let ((environment (make-hash-table :test #'equal)))
    (setf (gethash "?start" environment) '(:instant "2026-10-22T13:00:00Z")
          (gethash "?travel" environment) '(:duration 1800)
          (gethash "?day" environment) '(:date "2026-10-22")
          (gethash "?far" environment) '(:quantity 2 "km")
          (gethash "?near" environment) '(:quantity 500 "m"))
    (dolist (case '((("-" "?start" ("+" "?travel" (:duration 600))) (:instant "2026-10-22T12:20:00Z"))
                    (("-" "?start" (:instant "2026-10-22T12:00:00Z")) (:duration 3600))
                    (("+" "?day" ("days" 10)) (:date "2026-11-01"))
                    (("+" "?far" "?near") (:quantity 5/2 "km"))
                    (("in-unit" "?far" "m") (:quantity 2000 "m"))
                    (("/" "?travel" (:duration 600)) 3)
                    (("max" "?near" "?far") (:quantity 2 "km"))
                    (("weekday" "?day") 4)
                    (("date" "?start") (:date "2026-10-22"))))
      (destructuring-bind (expression expected) case
        (test-assert (equal (evaluate-expression expression environment) expected)
                     (format nil "~S computes ~S" expression expected))))
    (dolist (expression '(("/" "?travel" 0) ("+" "?day" ("hours" 5)) ("+" "?far" (:quantity 1 "kg"))))
      (test-assert (eq (test-error-code
                        (lambda () (evaluate-expression expression environment)))
                       ':evaluation)
                   (format nil "~S is an evaluation error" expression)))
    (test-assert (and (guard-holds-p '("<" "?near" "?far") environment)
                      (not (guard-holds-p '(">=" "?travel" (:duration 3600)) environment))
                      (guard-holds-p '("=" "?far" (:quantity 2000 "m")) environment))
                 "guards compare converted values")
    (test-assert (equal (expression-from-input #("-" "?start" "PT10M"))
                        '("-" "?start" (:duration 600)))
                 "durations written as text become duration literals"))
  nil)


(defun test-evaluation ()
  "Test that explicit negation and bounded rule evaluation produce the expected proofs."
  (let* ((schemas (loop for predicate in '("event.start" "event.cancelled" "event.departure")
                        collect (make-schema :predicate predicate
                                             :key (unless (string= predicate "event.cancelled") '("event"))
                                             :arguments (if (string= predicate "event.cancelled")
                                                            '((:name "event" :type :entity))
                                                            '((:name "event" :type :entity)
                                                              (:name "time" :type :instant))))))
         (lookup (lambda (name) (find name schemas :test #'string= :key #'schema-predicate)))
         (rule (make-rule :id "departure" :schema-function lookup
                          :premises '(("event.start" "?event" "?start")
                                      (:not ("event.cancelled" "?event")))
                          :bindings '(("?leave" ("-" "?start" "PT10M")))
                          :conclusion '("event.departure" "?event" "?leave")))
         (rules (list (list :owner 1 rule)))
         (view (make-instance 'relation-view :schema-function lookup)))
    (flet ((assert-tuple (id proposition)
             (seed-node view (make-instance 'relation-node :identifier id :proposition proposition
                                            :schema (funcall lookup (proposition-predicate proposition))
                                            :asserted-p t))))
      (assert-tuple :start '("event.start" "review" (:instant "2026-10-22T13:00:00Z")))
      (evaluate-rules view rules)
      (test-assert (null (view-holds view '("event.departure" "?event" "?time")))
                   "absence of a cancellation does not prove explicit negation")
      (assert-tuple :negative '(:not ("event.cancelled" "review")))
      (assert-tuple :positive '("event.cancelled" "review"))
      (evaluate-rules view rules :goals '("event.cancelled"))
      (test-assert (null (view-holds view '("event.departure" "?event" "?time")))
                   "goal pruning skips unrelated rules")
      (let ((*step-limit* 2)
            (limited (make-instance 'relation-view :schema-function lookup)))
        (seed-node limited (view-node view :start))
        (seed-node limited (view-node view :negative))
        (evaluate-rules limited rules)
        (test-assert (and (= (view-matches limited) 1) (null (view-incomplete limited)))
                     "a rule may conclude on its final step"))
      (evaluate-rules view rules)
      (let* ((result (first (view-holds view '("event.departure" "?event" "?time"))))
             (proof (first (node-justifications result))))
        (test-assert (and (equal (node-proposition result)
                                 '("event.departure" "review" (:instant "2026-10-22T12:50:00Z")))
                          (equal (getf proof :premises) '(:start :negative)))
                     "the proof names both matched premises in positive-then-negative order")
        (test-assert (eq (node-status view (view-node view :negative)) ':conflicted)
                     "opponents are marked as conflicted and can still match rules"))
      (let ((*match-limit* 0))
        (evaluate-rules view rules)
        (test-assert (equal (view-incomplete view) '("departure"))
                     "evaluation records incomplete rules if the match budget is exhausted"))
      (let ((alternative (copy-tree rule)))
        (setf (getf (rest alternative) :id) "alternative")
        (evaluate-rules view (list (list :owner 1 alternative)))
        (let ((result (first (view-holds view '("event.departure" "review" "?time")))))
          (test-assert (= 2 (length (node-justifications result)))
                       "different rules on the same premises contribute separate proofs")))))
  nil)

(-> test-view-proof () null)
(defun test-view-proof ()
  "Test that only complete eligible proofs pass, even if the graph contains cycles."
  (let* ((view  (make-instance 'relation-view))
         (root  (seed-node view (make-instance 'relation-node :identifier ':root)))
         (a     (seed-node view (make-instance 'relation-node :identifier ':a)))
         (b     (seed-node view (make-instance 'relation-node :identifier ':b)))
         (g     (seed-node view (make-instance 'relation-node :identifier ':g))))
    (flet ((passed-p (expected description &key (grounded-p t) blocked)
             (test-assert (eq expected
                              (view-proof-p view root
                                            :eligible-p       (lambda (node) (not (eq node blocked)))
                                            :direct-support-p (lambda (node) (and grounded-p (eq node g)))))
                          description)))
      (setf (node-justifications root) '((:premises (:a :b)))
            (node-justifications a)    '((:premises (:g)))
            (node-justifications b)    '((:premises (:missing))))
      (passed-p nil "A missing premise blocks an all-of proof.")
      (setf (node-justifications b) '((:premises (:missing)) (:premises (:g))))
      (passed-p t "An independent alternative proves the other premise.")
      (passed-p nil "An ineligible premise blocks an all-of proof." :blocked b)
      (passed-p nil "An ineligible root cannot be proved." :blocked root)
      (setf (node-justifications a) '((:premises (:b)) (:premises (:g)))
            (node-justifications b) '((:premises (:a))))
      (passed-p t "A grounded alternative proves both sides of the cycle.")
      (passed-p nil "An ungrounded cycle does not prove the root." :grounded-p nil)
      (setf (node-justifications root) '((:premises (:b :a))))
      (passed-p t "Reversing the premise order gives the same proof.")
      (setf (node-justifications root) '((:premises (:a :b :a))))
      (passed-p t "A repeated premise is satisfied by the same proof.")))
  nil)

(-> test-conflict-keys () null)
(defun test-conflict-keys ()
  "Compare keyed facts by value regardless of printer settings."
  (dolist (case '((:entity "a" "b" 1 :supported)
                  (:quantity (1 "km") (1000 "m") nil :conflicted)
                  (:quantity (1 "km") (1000 "kg") nil :supported)))
    (destructuring-bind (type left right print-limit status) case
      (let ((schema (make-schema :predicate "rate.lookup"
                                 :arguments `((:name "key" :type ,type)
                                              (:name "value" :type :number))
                                 :key '("key")))
            (view   (make-instance 'relation-view)))
        (loop for key in (list left right)
              for id from 1
              for claim = (make-proposition schema (list key id))
              do (seed-node view (make-instance 'relation-node :identifier id :schema schema
                                                               :proposition claim :asserted-p t)))
        (let ((*print-length* print-limit))
          (evaluate-rules view nil))
        (test-assert (eq (node-status view (view-node view 1)) status)
                     (format nil "conflict for ~S and ~S reflects term equality" left right)))))
  nil)

(-> test-query-arity () null)
(defun test-query-arity ()
  "Require complete argument lists for public queries."
  (let ((view (make-instance 'relation-view)))
    (seed-node view (make-instance 'relation-node :identifier 1 :asserted-p t
                                                :proposition '("point.x" 7)))
    (dolist (pattern '(("point.x") ("point.x" "?x" "?y")))
      (test-assert (and (null (view-holds view pattern))
                        (null (view-solve view (list pattern))))
                   "shorter and longer argument lists fail to match"))
    (test-assert (and (= 1 (length (view-holds view '("point.x" "?x"))))
                      (equal (first (first (view-solve view '(("point.x" "?x")))))
                             '(("?x" . 7))))
                 "a full match binds each variable"))
  nil)

(-> test-match-limits () null)
(defun test-match-limits ()
  "Charge misses, filters and explicit negations, and finish the last paid match."
  (let ((view (make-instance 'relation-view))
        (*step-limit* 2))
    (dotimes (i 100)
      (dolist (claim (list (list "point.x" i) (list :not (list "point.y" i))))
        (seed-node view (make-instance 'relation-node :identifier claim :proposition claim
                                                     :asserted-p t))))
    (dolist (case '(((("point.x" -1)) 64 t 2 0)
                    ((("point.x" "?x")) 64 nil 2 0)
                    ((("point.x" "?x")) 1 t 1 1)
                    ((("point.x" 98)) 64 t 2 1)
                    (((:not ("point.y" 0))) 64 t 0 0)
                    ((("point.x" "?x") (:not ("point.y" "?x"))) 64 t 2 1)))
      (destructuring-bind (patterns limit accept calls matches) case
        (let ((count 0))
          (multiple-value-bind (solutions cut-p)
              (view-solve view patterns :limit limit
                          :test (lambda (node) (declare (ignore node)) (incf count) accept))
            (test-assert (and cut-p (= count calls) (= matches (length solutions)))
                         (format nil "stop candidate inspection at the limit for ~S" patterns))))))
    (let ((*step-limit* 100))
      (multiple-value-bind (solutions cut-p) (view-solve view '(("point.x" 0)))
        (test-assert (and (not cut-p) (= (length solutions) 1))
                     "the last candidate completes the search without a false cutoff"))))
  nil)

(-> test-indexing () null)
(defun test-indexing ()
  "Index each supported node once per view, even when support arrives later."
  (dolist (claim '(("event.open" "review") (:not ("event.open" "review"))))
    (let ((node (make-instance 'relation-node :identifier 1 :proposition claim))
          (view (make-instance 'relation-view)))
      (seed-node view node)
      (test-assert (null (view-holds view claim)) "unsupported facts do not match")
      (setf (node-justifications node) '((:premises nil)))
      (dolist (target (list view (make-instance 'relation-view)))
        (seed-node target node)
        (seed-node target node)
        (test-assert (and (equal (view-holds target claim) (list node))
                          (= (length (view-solve target (list claim))) 1))
                     "repeated seeding indexes supported facts once in each view"))))
  nil)

(defun run-tests ()
  "Run the Datalisp tests."
  (let ((*test-checks* 0))
    (mapc #'funcall (list #'test-terms #'test-schemas #'test-rule-validation #'test-rule-computations
                         #'test-evaluation #'test-view-proof #'test-conflict-keys #'test-query-arity
                         #'test-match-limits #'test-indexing))
    (format t "~&Datalisp passed ~D checks.~%" *test-checks*))
  nil)
