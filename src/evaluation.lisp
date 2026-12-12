(in-package #:datalisp)

(defclass relation-node ()
  ((identifier
    :initarg       :identifier
    :reader        node-identifier
    :documentation "The key used to look up this node in a view.")
   (proposition
    :initarg       :proposition
    :initform      nil
    :reader        node-proposition
    :type          list
    :documentation "The canonical proposition, or NIL before the assertion is formalized.")
   (schema
    :initarg       :schema
    :initform      nil
    :reader        node-schema
    :type          (option list)
    :documentation "The predicate schema visible in this evaluation.")
   (asserted-p
    :initarg :asserted-p
    :initform nil
    :reader node-asserted-p
    :documentation "Whether the node was asserted independently of the rules.")
   (justifications
    :initform      nil
    :accessor      node-justifications
    :type          list
    :documentation "The rules, premises and bindings of each derivation.")
   (bases
    :initform      nil
    :accessor      node-bases
    :type          list
    :documentation "The minimal basis sets supporting the fact.")
   (conflicts
    :initform      nil
    :accessor      node-conflicts
    :type          list
    :documentation "The supported facts that contradict this one.")
   )
  (:documentation "One asserted or derived proposition and the recorded proof alternatives."))

(defclass relation-view ()
  ((schema-function
    :initarg :schema-function
    :initform (constantly nil)
    :reader view--schema-function
    :documentation "A function from a predicate name to a schema or NIL.")
   (basis-order
    :initarg :basis-order
    :initform nil
    :reader view--basis-order
    :documentation "An ordered list of optional provenance tags.")
   (nodes
    :initform      (make-hash-table :test #'equal)
    :reader        view-nodes
    :type          hash-table
    :documentation "Evaluated claims by identifier, stored and derived.")
   (supported
    :initform      (make-hash-table :test #'equal)
    :reader        view--supported
    :type          hash-table
    :documentation "Supported positive nodes by predicate.")
   (negated
    :initform      (make-hash-table :test #'equal)
    :reader        view--negated
    :type          hash-table
    :documentation "Supported negated nodes by predicate.")
   (argument-index
    :initform      (make-hash-table :test #'equal)
    :reader        view--argument-index
    :type          hash-table
    :documentation "Supported positive nodes by (PREDICATE POSITION STRING-TERM).")
   (incomplete
    :initform      nil
    :accessor      view-incomplete
    :type          list
    :documentation "Identifiers of rules whose evaluation hit a work limit.")
   (errors
    :initform      nil
    :accessor      view-errors
    :type          list
    :documentation "The plists that describe failed rule computations.")
   (matches
    :initform      0
    :accessor      view-matches
    :type          (integer 0)
    :documentation "Rule conclusions derived so far.")
   (steps
    :initform      0
    :accessor      view--steps
    :type          (integer 0)
    :documentation "Candidate claims examined so far.")
   )
  (:documentation "The propositions and proofs from a bounded rule evaluation."))

(defgeneric conclusion-node (view proposition &key rule owner version premises)
  (:documentation "Return the canonical node for a conclusion and optionally a proof identifier."))

(defmethod conclusion-node ((view relation-view) proposition &key rule owner version premises)
  (declare (ignore rule owner version premises))
  (or (view-node view proposition)
      (make-instance 'relation-node :identifier proposition :proposition proposition
                     :schema (funcall (view--schema-function view)
                                      (proposition-predicate proposition)))))

(-> seed-node (relation-view relation-node) relation-node)
(defun seed-node (view node)
  "Register NODE by identifier and index it if it supports a proposition."
  (let ((canonical (ensure-gethash (node-identifier node) (view-nodes view) node)))
    (when (and (node-proposition canonical) (node-supported-p canonical))
      (view--index-supported view canonical))
    canonical))

(defparameter *match-limit* 4096
  "Maximum rule conclusions before evaluation is marked incomplete.")

(defparameter *step-limit* 250000
  "Maximum candidate claims examined before evaluation is marked incomplete.")

(defparameter *error-limit* 32
  "The most rule evaluation errors one view retains.")

(-> node-supported-p (relation-node) boolean)
(defun node-supported-p (node)
  "Return true when an applicable support or a derivation supports NODE."
  (and (or (node-justifications node)
           (node-asserted-p node))
       t))

(-> node-derived-p (relation-node) boolean)
(defun node-derived-p (node)
  "Return true when a rule derives NODE."
  (and (node-justifications node) t))

(-> node-negated-p (relation-node) boolean)
(defun node-negated-p (node)
  "Return true when NODE claims an explicit negation."
  (negation-p (node-proposition node)))

(-> node-status (relation-view relation-node) keyword)
(defun node-status (view node)
  "Return NODE's logical status: :SUPPORTED, :CONFLICTED, :REFUTED, or :UNKNOWN.

A supported claim contradicted by another supported claim is conflicted; an
unsupported claim whose explicit negation is supported is refuted."
  (cond
    ((and (node-supported-p node) (node-conflicts node))
     ':conflicted)
    ((node-supported-p node)
     ':supported)
    ((and (node-proposition node) (view--opposites view node))
     ':refuted)
    (t
     ':unknown)))

(-> view--opposites (relation-view relation-node) list)
(defun view--opposites (view node)
  "Return all supported claims in VIEW that explicitly contradict NODE.

Storage scope identifies ownership, not a separate truth domain within a view."
  (let* ((proposition (node-proposition node))
         (opposite    (if (negation-p proposition)
                          (second proposition)
                          (list :not proposition)))
         (index       (if (node-negated-p node)
                          (view--supported view)
                          (view--negated view))))
    (remove-if-not
     (lambda (candidate)
       (propositions-equal-p opposite (node-proposition candidate)))
     (gethash (proposition-predicate proposition) index))))


(-> view--basis-set (relation-view list) list)
(defun view--basis-set (view bases)
  "Return BASES as a canonical, duplicate-free basis set."
  (remove-if-not (lambda (basis) (member basis bases)) (view--basis-order view)))

(-> node-add-basis-set (relation-node list) null)
(defun node-add-basis-set (node set)
  "Add basis SET to NODE, keeping every minimal set.

Canonical sets draw from the four bases, so there are at most sixteen sets."
  (let ((sets (node-bases node)))
    (unless (some (lambda (existing) (subsetp existing set)) sets)
      (setf (node-bases node)
            (cons set (remove-if (lambda (existing) (subsetp set existing)) sets)))))
  nil)

(-> view--premise-basis-sets (relation-view list) list)
(defun view--premise-basis-sets (view premises)
  "Return every distinct union of one basis set from each of PREMISES.

Canonicalizing after each premise bounds the intermediate result by the
sixteen subsets of the four bases, rather than the number of proof paths."
  (let ((sets (list nil)))
    (dolist (premise premises sets)
      (setf sets
            (remove-duplicates
             (loop for set in sets
                   append (loop for alternative in (node-bases premise)
                                collect (view--basis-set view (append set alternative))))
             :test #'equal)))))
(-> view--index-supported (relation-view relation-node) null)
(defun view--index-supported (view node)
  "Index supported NODE for rule matching, once."
  (let* ((proposition (node-proposition node))
         (predicate   (proposition-predicate proposition)))
    (if (node-negated-p node)
        (pushnew node (gethash predicate (view--negated view)))
        (unless (member node (gethash predicate (view--supported view)))
          (push node (gethash predicate (view--supported view)))
          (loop for term in (proposition-arguments proposition)
                for position from 0
                when (stringp term)
                  do (push node (gethash (list predicate position term)
                                         (view--argument-index view)))))))
  nil)

(-> view--rule-order (list) list)
(defun view--rule-order (rules)
  "Return RULES so that each runs after every rule concluding a predicate it reads."
  (let ((producers (make-hash-table :test #'equal))
        (visited   (make-hash-table :test #'eq))
        (ordered   nil))
    (dolist (item rules)
      (push item (gethash (rule-conclusion-predicate (third item)) producers)))
    (labels ((visit (item)
               (unless (gethash item visited)
                 (setf (gethash item visited) t)
                 (dolist (predicate (rule-premise-predicates (third item)))
                   (mapc #'visit (gethash predicate producers)))
                 (push item ordered))))
      (mapc #'visit rules))
    (nreverse ordered)))

(-> relevant-rules (list list) list)
(defun relevant-rules (rules goals)
  "Return the RULES that can contribute to predicates in GOALS, or all when GOALS is empty."
  (if (null goals)
      rules
      (let ((needed  (make-hash-table :test #'equal))
            (pending (copy-list goals)))
        (loop while pending
              do (let ((predicate (pop pending)))
                   (unless (gethash predicate needed)
                     (setf (gethash predicate needed) t)
                     (dolist (item rules)
                       (when (string= (rule-conclusion-predicate (third item))
                                      predicate)
                         (setf pending (append (rule-premise-predicates (third item))
                                               pending)))))))
        (remove-if-not (lambda (item)
                         (gethash (rule-conclusion-predicate (third item)) needed))
                       rules))))

(-> view--candidates (relation-view list list) list)
(defun view--candidates (view pattern environment)
  "Return supported nodes that could match positive PATTERN under ENVIRONMENT.

A bound or literal string argument selects candidates through the argument index."
  (let ((predicate (first pattern)))
    (loop for item in (rest pattern)
          for position from 0
          for value = (if (variable-p item)
                          (rest (assoc item environment :test #'string=))
                          item)
          when (stringp value)
            do (return-from view--candidates
                 (values (gethash (list predicate position value)
                                  (view--argument-index view)))))
    (values (gethash predicate (view--supported view)))))

(-> pattern-match (list list list) (values list boolean))
(defun pattern-match (pattern proposition environment)
  "Extend ENVIRONMENT so PATTERN's arguments match PROPOSITION's, or fail.

Return the extended environment and whether matching succeeded."
  (let ((result environment)
        (terms  (proposition-arguments proposition)))
    (loop for item in (rest pattern)
          for term = (if terms (pop terms) (return-from pattern-match (values nil nil)))
          do (if (variable-p item)
                 (let ((bound (assoc item result :test #'string=)))
                   (cond
                     ((null bound)
                      (push (cons item term) result))
                     ((not (term= (rest bound) term))
                      (return-from pattern-match (values nil nil)))))
                 (unless (term= item term)
                   (return-from pattern-match (values nil nil)))))
    (if terms (values nil nil) (values result t))))

(-> substitute-term (t list) t)
(defun substitute-term (item environment)
  "Return the value from ENVIRONMENT if ITEM is a bound variable. Otherwise return ITEM."
  (if (variable-p item)
      (if-let ((binding (assoc item environment :test #'string=))) (rest binding) item)
      item))

(-> instantiate-pattern (list list) list)
(defun instantiate-pattern (pattern environment)
  "Replace the bound variables in PATTERN with their values from ENVIRONMENT."
  (if (negation-p pattern)
      (list :not (instantiate-pattern (second pattern) environment))
      (cons (first pattern)
            (mapcar (lambda (item) (substitute-term item environment))
                    (rest pattern)))))

(-> pattern--instantiate (list list) list)
(defun pattern--instantiate (pattern environment)
  "Return PATTERN with its variables replaced by their values in ENVIRONMENT."
  (if (negation-p pattern)
      (list :not (pattern--instantiate (second pattern) environment))
      (cons (first pattern)
            (mapcar (lambda (item)
                      (if (variable-p item)
                          (rest (assoc item environment :test #'string=))
                          item))
                    (rest pattern)))))

(-> view--negation-nodes (relation-view list list &key (:test (option function))) list)
(defun view--negation-nodes (view pattern environment &key test)
  "Return all supported explicit negations of PATTERN under ENVIRONMENT.

When TEST is given, include only negations it accepts. Distinct visible scopes
are independent support paths even when their propositions agree."
  (let ((atom (pattern--instantiate pattern environment)))
    (remove-if-not (lambda (node)
                     (and (propositions-equal-p
                           (second (node-proposition node)) atom)
                          (or (null test) (funcall test node))))
                   (gethash (first atom) (view--negated view)))))

(-> view--record-error (relation-view list string) null)
(defun view--record-error (view instance message)
  "Record a failed rule computation in VIEW."
  (destructuring-bind (owner version rule) instance
    (when (< (length (view-errors view)) *error-limit*)
      (pushnew (list :rule (getf (rest rule) :id) :owner owner :version version :message message)
               (view-errors view) :test #'equal)))
  nil)

(-> view--conclude (relation-view list list list) null)
(defun view--conclude (view instance premises environment)
  "Derive a conclusion from a complete match of PREMISES."
  (destructuring-bind (owner version rule) instance
    (let ((table (make-hash-table :test #'equal)))
      (loop for (variable . value) in environment
            do (setf (gethash variable table) value))
      (handler-case
          (progn
            (dolist (binding (getf (rest rule) :bindings))
              (setf (gethash (first binding) table)
                    (evaluate-expression (second binding) table)))
            (when (every (lambda (guard) (guard-holds-p guard table))
                         (getf (rest rule) :guards))
              (let* ((pattern     (getf (rest rule) :conclusion))
                     (proposition (pattern--instantiate
                                   pattern
                                   (loop for variable being the hash-keys of table using (hash-value value)
                                         collect (cons variable value))))
                     (schema      (funcall (view--schema-function view)
                                           (proposition-predicate proposition))))
                (unless (and schema (proposition-valid-p proposition schema))
                  (datalisp--fail ':evaluation proposition
                                  "The conclusion does not fit the schema of ~A."
                                  (proposition-predicate proposition)))
                (multiple-value-bind (node proof-id)
                    (conclusion-node view proposition :rule rule :owner owner :version version :premises premises)
                  (let* ((node        (seed-node view node))
                         (identifiers (mapcar #'node-identifier premises))
                         (rule-id     (getf (rest rule) :id))
                         (proof-id    (or proof-id (list rule-id owner version identifiers))))
                    (unless (find proof-id (node-justifications node)
                                  :key (lambda (proof) (getf proof :id)) :test #'equal)
                      (incf (view-matches view))
                      (push (list :id proof-id :rule rule-id :owner owner :version version
                                  :premises identifiers
                                  :bindings (loop for binding in (getf (rest rule) :bindings)
                                                  collect (cons (first binding) (gethash (first binding) table))))
                            (node-justifications node))
                      (dolist (set (view--premise-basis-sets view premises))
                        (node-add-basis-set node set))
                      (view--index-supported view node)))))))
        (datalisp-error (condition)
          (view--record-error view instance (datalisp-error-message condition))))))
  nil)

(-> view--run-rule (relation-view list) null)
(defun view--run-rule (view item)
  "Derive every conclusion of one rule instance ITEM, (OWNER VERSION RULE), within limits."
  (destructuring-bind (owner version rule) item
    (declare (ignore owner version))
    (let ((positive (remove-if #'negation-p (getf (rest rule) :premises)))
          (negative (remove-if-not #'negation-p (getf (rest rule) :premises))))
      (labels ((exhausted-p ()
                 (or (>= (view-matches view) *match-limit*)
                     (>= (view--steps view) *step-limit*)))

               (match-negative (patterns environment premises)
                 (cond
                   ((exhausted-p)
                    (pushnew (getf (rest rule) :id) (view-incomplete view)
                             :test #'string=))
                   ((null patterns)
                    (view--conclude view item (reverse premises) environment))
                   (t
                    (dolist (node (view--negation-nodes
                                   view (second (first patterns)) environment))
                      (when (exhausted-p)
                        (pushnew (getf (rest rule) :id) (view-incomplete view)
                                 :test #'string=)
                        (return))
                      (incf (view--steps view))
                      (match-negative (rest patterns) environment (cons node premises))))))

               (match (patterns environment premises)
                 (cond
                   ((exhausted-p)
                    (pushnew (getf (rest rule) :id) (view-incomplete view)
                             :test #'string=))
                   ((null patterns)
                    (match-negative negative environment premises))
                   (t
                    (dolist (node (view--candidates view (first patterns) environment))
                      (when (exhausted-p)
                        (pushnew (getf (rest rule) :id) (view-incomplete view)
                                 :test #'string=)
                        (return))
                      (incf (view--steps view))
                      (multiple-value-bind (extended matched-p)
                          (pattern-match (first patterns) (node-proposition node)
                                            environment)
                        (when matched-p
                          (match (rest patterns) extended (cons node premises)))))))))
        (match positive nil nil))))
  nil)

(-> view--conflict-key (list) list)
(defun view--conflict-key (key)
  "Normalize quantity arguments in a proposition key for EQUAL comparison."
  (cons (first key)
        (loop for term in (rest key)
              collect (if (and (consp term) (eq (first term) :quantity))
                          (multiple-value-list (term-comparable-key term))
                          term))))

(-> view--detect-conflicts (relation-view) null)
(defun view--detect-conflicts (view)
  "Mark supported claims that disagree on a keyed value or contradict a negation."
  (let ((groups (make-hash-table :test #'equal)))
    (loop for node being the hash-values of (view-nodes view)
          when (and (node-proposition node) (node-supported-p node))
            do (if (node-negated-p node)
                   (dolist (positive (view--opposites view node))
                     (pushnew (node-identifier positive)
                              (node-conflicts node) :test #'equal)
                     (pushnew (node-identifier node)
                              (node-conflicts positive) :test #'equal))
                   (when-let ((key (and (node-schema node)
                                        (proposition-key (node-proposition node)
                                                          (node-schema node)))))
                     (push node (gethash (view--conflict-key key) groups)))))
    (loop for nodes being the hash-values of groups
          do (dolist (node nodes)
               (dolist (other nodes)
                 (unless (or (eq node other)
                             (propositions-equal-p (node-proposition node)
                                                             (node-proposition other)))
                   (pushnew (node-identifier other) (node-conflicts node)
                            :test #'equal))))))
  nil)

(-> evaluate-rules (relation-view list &key (:goals list)) relation-view)
(defun evaluate-rules (view instances &key goals)
  "Derive conclusions in VIEW from acyclic rule INSTANCES.

Each instance is a list of the owner key, the version and the validated rule.
If GOALS is supplied, use only rules that contribute to those predicates.
Returns VIEW. Inspect VIEW-INCOMPLETE and VIEW-ERRORS for evaluation failures."
  (dolist (item (view--rule-order (relevant-rules instances goals)))
    (view--run-rule view item))
  (view--detect-conflicts view)
  view)

(-> view-node (relation-view t) (option relation-node))
(defun view-node (view identifier)
  "Return VIEW's evaluated claim IDENTIFIER, or NIL."
  (values (gethash identifier (view-nodes view))))

(-> view-proof-p (relation-view relation-node &key (:eligible-p function) (:direct-support-p function)) boolean)
(defun view-proof-p (view node &key (eligible-p (constantly t)) (direct-support-p (constantly nil)))
  "Return T if NODE has a finite proof in VIEW, or NIL otherwise.

ELIGIBLE-P filters nodes, including NODE itself. DIRECT-SUPPORT-P tests whether
an eligible node needs no justification. The defaults admit all nodes and
provide no direct support. Both predicates take a node and must give stable
answers without changing the graph during this call.

Any justification suffices if all of its premises have proofs. A missing
or ineligible premise prevents that justification from proving the node.
An explicit empty premise list needs no other proof. A cycle alone is not a proof."
  (let ((seen       (make-hash-table :test #'eq))
        (proved     (make-hash-table :test #'eq))
        (dependents (make-hash-table :test #'eq))
        (pending    nil)
        (ready      nil))
    (labels ((visit (candidate)
               (unless (gethash candidate seen)
                 (setf (gethash candidate seen) t)
                 (when (funcall eligible-p candidate)
                   (push candidate pending))))

             (prove (candidate)
               (when (eq candidate node)
                 (return-from view-proof-p t))
               (unless (gethash candidate proved)
                 (setf (gethash candidate proved) t)
                 (push candidate ready)))

             (register-justification (candidate justification)
               (let ((identifiers (getf justification :premises ':missing)))
                 (when (proper-list-p identifiers)
                   (let ((premises (mapcar (lambda (id) (view-node view id)) identifiers)))
                     (when (every #'identity premises)
                       (if (null premises)
                           (prove candidate)
                           ;; Count and register every occurrence, even repeated premises.
                           (let ((link (list (length premises) candidate)))
                             (dolist (premise premises)
                               (push link (gethash premise dependents))
                               (visit premise))))))))))
      ;; Register all premise links before processing any proved nodes.
      (visit node)
      (loop while pending
            do (let ((candidate (pop pending)))
                 (if (funcall direct-support-p candidate)
                     (prove candidate)
                     (dolist (justification (node-justifications candidate))
                       (register-justification candidate justification)))))
      (loop while ready
            do (dolist (link (gethash (pop ready) dependents))
                 (when (zerop (decf (first link)))
                   (prove (second link)))))))
  nil)

(-> view-holds (relation-view list) list)
(defun view-holds (view pattern)
  "Return VIEW's supported claims matching PATTERN, a proposition with variables.

A negated PATTERN matches supported explicit negations."
  (let ((negated-p (negation-p pattern))
        (atom      (proposition-atom pattern)))
    (remove-if-not
     (lambda (node)
       (nth-value 1 (pattern-match atom
                                      (proposition-atom
                                       (node-proposition node))
                                      nil)))
     (if negated-p
         (gethash (first atom) (view--negated view))
         (gethash (first atom) (view--supported view))))))


;;;; -- Queries --

(defparameter *solution-limit* 64
  "The most solutions one pattern query returns.")

(-> view-solve (relation-view list &key (:limit integer) (:test (option function)))
    (values list boolean))
(defun view-solve (view patterns &key (limit *solution-limit*) test)
  "Return joint solutions for PATTERNS using VIEW's supported facts.

Each solution is (BINDINGS . NODES). BINDINGS is an alist mapping variables to
terms. NODES lists the facts matching positive patterns in order, then the explicit
negations required by negative patterns. If TEST is supplied, use only facts it accepts.
The second value is true if a result or step limit stopped the search; further
solutions may then exist."
  (let ((positive  (remove-if #'negation-p patterns))
        (negative  (remove-if-not #'negation-p patterns))
        (solutions nil)
        (count     0)
        (steps     0)
        (cut-p     nil))
    (labels ((match-negative (remaining environment nodes)
               (cond
                 ((or (>= count limit) (>= steps *step-limit*))
                  (setf cut-p t))
                 ((null remaining)
                  (incf count)
                  (push (cons (reverse environment) (reverse nodes)) solutions))
                 (t
                  (dolist (node (view--negation-nodes
                                 view (second (first remaining)) environment :test test))
                    (when (or (>= count limit) (>= steps *step-limit*))
                      (setf cut-p t)
                      (return))
                    (incf steps)
                    (match-negative (rest remaining) environment (cons node nodes))))))

             (match (remaining environment nodes)
               (cond
                 ((or (>= count limit) (>= steps *step-limit*))
                  (setf cut-p t))
                 ((null remaining)
                  (match-negative negative environment nodes))
                 (t
                  (dolist (node (remove-if-not (lambda (node) (or (null test) (funcall test node)))
                                               (view--candidates view (first remaining)
                                                                      environment)))
                    (incf steps)
                    (multiple-value-bind (extended matched-p)
                        (pattern-match (first remaining) (node-proposition node)
                                          environment)
                      (when matched-p
                        (match (rest remaining) extended (cons node nodes)))))))))
      (match positive nil nil))
    (values (nreverse solutions) cut-p)))

(-> pattern-display (list) string)
(defun pattern-display (pattern)
  "Return PATTERN, possibly negated and with variables, as compact text."
  (if (negation-p pattern)
      (format nil "not ~A" (pattern-display (second pattern)))
      (format nil "~A(~{~A~^, ~})" (first pattern)
              (mapcar (lambda (item)
                        (if (variable-p item) item (term-display item)))
                      (rest pattern)))))
