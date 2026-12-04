(defpackage #:datalisp
  (:documentation "A library for evaluating typed, nonrecursive rules in Common Lisp.")
  (:use #:cl)
  (:import-from #:alexandria #:if-let #:when-let #:proper-list-p #:ensure-gethash)
  (:import-from #:serapeum #:->)
  (:import-from #:sexp-store #:plist-schema-p)
  (:export
   #:datalisp-error #:datalisp-error-code #:datalisp-error-subject #:datalisp-error-message
   #:parse-utc-timestamp #:rfc3339->universal-time #:format-utc-timestamp
   #:term-type #:term-type-of #:term-p #:term-matches-type-p
   #:term-from-input #:term-compare #:term= #:term-display
   #:parse-instant #:parse-date #:parse-duration #:format-duration
   #:instant-time #:make-instant #:unit-dimension #:unit-factor
   #:predicate-name-p #:argument-name-p #:make-schema #:schema-p
   #:schema-predicate #:schema-arguments #:schema-key #:schema-argument-types
   #:make-proposition #:proposition-valid-p #:propositions-equal-p #:proposition-atom
   #:proposition-predicate #:proposition-arguments #:proposition-key #:proposition-display
   #:variable-p #:negation-p #:parse-pattern #:pattern-variables #:pattern-match
   #:instantiate-pattern #:substitute-term #:pattern-display
   #:term-types-compatible-p #:check-pattern-types
   #:make-rule #:rule-p #:rule-name-p #:rule-premise-atom #:rule-premise-predicates
   #:rule-conclusion-predicate #:rules-acyclic-p
   #:expression-call-p #:expression-variables #:expression-from-input #:evaluate-expression #:guard-holds-p
   #:relation-view #:relation-node #:node-identifier #:node-proposition #:node-schema
   #:node-asserted-p #:date-universal-time #:term-comparable-key
   #:node-justifications #:node-bases #:node-conflicts #:node-add-basis-set
   #:node-supported-p #:node-derived-p #:node-negated-p #:node-status
   #:view-node #:view-nodes #:view-errors #:view-incomplete #:view-matches #:view-proof-p
   #:relevant-rules
   #:view-holds #:view-solve #:seed-node #:evaluate-rules #:conclusion-node
   #:*match-limit* #:*step-limit* #:*solution-limit*))

(in-package #:datalisp)

(deftype option (type)
  "The type of either NIL or a value of TYPE."
  `(or null ,type))

(deftype timestamp ()
  "A Common Lisp universal-time timestamp."
  '(integer 0))

(define-condition datalisp-error (error)
  ((code
    :initarg :code
    :reader datalisp-error-code
    :documentation "The category of the error.")
   (subject
    :initarg :subject
    :reader datalisp-error-subject
    :documentation "The value associated with the error.")
   (message
    :initarg :message
    :reader datalisp-error-message
    :documentation "A description of the error."))
  (:report (lambda (condition stream)
             (write-string (datalisp-error-message condition) stream)))
  (:documentation "An invalid term, schema, proposition or rule, or a failed rule computation."))

(-> term--nonblank-string-p (t) boolean)
(defun term--nonblank-string-p (value)
  "Return true if VALUE is a string with a non-whitespace character."
  (and (stringp value)
       (or (not (serapeum:blankp value))
           (and (position-if (lambda (character)
                              (or (char= character #\Vt)
                                  (char= character (code-char #xa0))))
                            value)
                t))))
