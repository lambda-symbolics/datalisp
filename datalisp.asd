(asdf:defsystem #:datalisp
  :description "A typed rule engine for Common Lisp."
  :license "COLL-Attribution"
  :depends-on (#:alexandria #:serapeum #:sexp-config #:sexp-store)
  :serial t
  :pathname "src/"
  :components ((:file "package")
               (:file "time")
               (:file "terms")
               (:file "schemas")
               (:file "rules")
               (:file "evaluation"))
  :in-order-to ((asdf:test-op (asdf:test-op #:datalisp/tests))))

(asdf:defsystem #:datalisp/tests
  :depends-on (#:datalisp)
  :pathname "tests/"
  :components ((:file "tests"))
  :perform (asdf:test-op (operation component)
             (uiop:symbol-call '#:datalisp '#:run-tests)))
