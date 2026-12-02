(in-package #:datalisp)

;;;; -- Knowledge Terms --

(defparameter *units*
  '(("m" :length 1) ("km" :length 1000) ("cm" :length 1/100) ("mm" :length 1/1000)
    ("mi" :length 201168/125) ("ft" :length 381/1250)
    ("g" :mass 1) ("kg" :mass 1000) ("mg" :mass 1/1000) ("lb" :mass 45359237/100000)
    ("s" :time 1) ("min" :time 60) ("h" :time 3600) ("d" :time 86400)
    ("B" :data 1) ("KB" :data 1000) ("MB" :data 1000000) ("GB" :data 1000000000)
    ("KiB" :data 1024) ("MiB" :data 1048576) ("GiB" :data 1073741824)
    ("%" :ratio 1/100))
  "Known units as (NAME DIMENSION FACTOR), FACTOR converting to the base unit.

Three uppercase letters name a currency, a dimension of its own that converts
only to itself.")

(defparameter *string-limit* 2000
  "The maximum characters in one string term.")

(deftype term-type ()
  "The value types a schema argument may require."
  '(member :entity :string :number :boolean :instant :date :duration :quantity))


;;;; -- Errors --

(-> datalisp--fail (keyword t string &rest t) nil)
(defun datalisp--fail (code subject control &rest arguments)
  "Signal DATALISP-ERROR with CODE about SUBJECT and a formatted message."
  (error 'datalisp-error
         :code    code
         :subject subject
         :message (apply #'format nil control arguments)))


;;;; -- Units --

(-> unit-dimension (t) (option t))
(defun unit-dimension (unit)
  "Return UNIT's dimension, or NIL when UNIT is not a known unit."
  (cond
    ((not (stringp unit))
     nil)
    ((assoc unit *units* :test #'string=)
     (second (assoc unit *units* :test #'string=)))
    ((and (= (length unit) 3) (every #'upper-case-p unit))
     (list :currency unit))
    (t
     nil)))

(-> unit-factor (string) rational)
(defun unit-factor (unit)
  "Return the factor converting UNIT to its dimension's base unit."
  (if-let ((entry (assoc unit *units* :test #'string=))) (third entry) 1))


;;;; -- Time Parsing --

(-> parse-instant (string) (option integer))
(defun parse-instant (text)
  "Return ISO-8601 TEXT as universal time, or NIL for invalid or unsupported instants.

Accept optional seconds and colonless offsets through 14:59; require a zone."
  (parse-utc-timestamp text :profile ':knowledge))

(-> parse-date (string) (option string))
(defun parse-date (text)
  "Return canonical YYYY-MM-DD when TEXT is exactly a valid date, or NIL."
  (and (= (length text) 10)
       (timestamp--date-parts text)
       text))

(-> date-universal-time (string) integer)
(defun date-universal-time (date)
  "Return the universal time at the start of canonical DATE in UTC."
  (multiple-value-bind (year month day) (timestamp--date-parts date)
    (encode-universal-time 0 0 0 day month year 0)))

(-> parse-duration (t) (option integer))
(defun parse-duration (value)
  "Return the seconds of VALUE, an integer or ISO-8601 PnWnDTnHnMnS text, or NIL.

Years and months have no fixed length and are rejected."
  (cond
    ((integerp value)
     value)
    ((not (stringp value))
     nil)
    (t
     (let* ((negative-p (and (plusp (length value)) (char= (char value 0) #\-)))
            (text       (string-upcase (if negative-p (subseq value 1) value)))
            (total      0)
            (number     nil)
            (time-p     nil)
            (seen-p     nil))
       (block nil
         (unless (and (> (length text) 1) (char= (char text 0) #\P))
           (return nil))
         (loop for index from 1 below (length text)
               for character = (char text index)
               do (cond
                    ((digit-char-p character)
                     (setf number (+ (* 10 (or number 0)) (digit-char-p character))))
                    ((char= character #\T)
                     (when (or time-p number)
                       (return nil))
                     (setf time-p t))
                    (t
                     (unless number
                       (return nil))
                     (let ((factor
                             (cond
                               ((and (not time-p) (char= character #\W))
                                604800)
                               ((and (not time-p) (char= character #\D))
                                86400)
                               ((and time-p (char= character #\H))
                                3600)
                               ((and time-p (char= character #\M))
                                60)
                               ((and time-p (char= character #\S))
                                1))))
                       (unless factor
                         (return nil))
                       (incf total (* number factor))
                       (setf number nil
                             seen-p t)))))
         (when (or number (not seen-p))
           (return nil))
         (if negative-p (- total) total))))))

(-> format-duration (integer) string)
(defun format-duration (seconds)
  "Return SECONDS as compact text such as 1d 2h 30m."
  (if (zerop seconds)
      "0s"
      (let ((parts     nil)
            (remaining (abs seconds)))
        (loop for (unit size) in '(("d" 86400) ("h" 3600) ("m" 60) ("s" 1))
              do (multiple-value-bind (count rest) (floor remaining size)
                   (when (plusp count)
                     (push (format nil "~D~A" count unit) parts))
                   (setf remaining rest)))
        (format nil "~:[~;-~]~{~A~^ ~}" (minusp seconds) (nreverse parts)))))


;;;; -- Terms --

(-> term-type-of (t) (option keyword))
(defun term-type-of (term)
  "Return the value type of canonical TERM, or NIL when TERM is not a term.

Strings report :STRING; whether a string is an entity is the schema's choice."
  (cond
    ((stringp term)
     (and (<= (length term) *string-limit*) ':string))
    ((rationalp term)
     ':number)
    ((member term '(:true :false))
     ':boolean)
    ((not (proper-list-p term))
     nil)
    ((and (eq (first term) :instant) (= (length term) 2)
          (stringp (second term))
          (let ((time (parse-instant (second term))))
            (and time (string= (format-utc-timestamp time) (second term)))))
     ':instant)
    ((and (eq (first term) :date) (= (length term) 2)
          (stringp (second term))
          (parse-date (second term)))
     ':date)
    ((and (eq (first term) :duration) (= (length term) 2)
          (integerp (second term)))
     ':duration)
    ((and (eq (first term) :quantity) (= (length term) 3)
          (rationalp (second term))
          (unit-dimension (third term)))
     ':quantity)
    (t
     nil)))

(-> term-p (t) boolean)
(defun term-p (value)
  "Return true when VALUE is one canonical knowledge term."
  (and (term-type-of value) t))

(-> term-matches-type-p (t keyword) boolean)
(defun term-matches-type-p (term type)
  "Return true when canonical TERM is a value of schema TYPE."
  (let ((actual (term-type-of term)))
    (and actual
         (if (eq type ':entity)
             (and (eq actual ':string) (term--nonblank-string-p term))
             (eq actual type))
         t)))

(-> instant-time (list) integer)
(defun instant-time (term)
  "Return the universal time of instant TERM."
  (parse-instant (second term)))

(-> make-instant (integer) list)
(defun make-instant (universal-time)
  "Return the canonical instant term for UNIVERSAL-TIME."
  (list :instant (format-utc-timestamp universal-time)))

(-> term--number (t) (option rational))
(defun term--number (value)
  "Return VALUE as an exact rational, or NIL when it is not a real number."
  (typecase value
    (rational
     value)
    (float
     (rationalize value))
    (otherwise
     nil)))

(-> term-from-input (t keyword) t)
(defun term-from-input (value type)
  "Return the canonical term of TYPE for VALUE as written by a model or person.

Strings are parsed according to TYPE, so an instant may be given as ISO text
and a duration as PT30M or seconds. Quantities are written as a list or object
of magnitude and unit. Signal DATALISP-ERROR with a corrective message when
VALUE cannot be a TYPE."
  (flet ((fail (expected)
           (datalisp--fail ':invalid-term value
                            "Expected ~A, not ~S." expected value)))
    (ecase type
      ((:entity :string)
       (unless (and (stringp value)
                    (<= (length value) *string-limit*)
                    (or (eq type ':string) (term--nonblank-string-p value)))
         (fail (if (eq type ':entity) "an entity identifier string" "a string")))
       value)
      (:number
       (or (term--number value)
           (and (stringp value)
                (handler-case
                    (term--number
                     (sexp-config:read-source
                      value (sexp-config:make-source-grammar
                              :label                     "numeric term"
                              :maximum-depth             0
                              :maximum-nodes             1
                              :line-comments-permitted-p nil
                              :allowed-atom-predicate    #'realp
                              :read-default-float-format *read-default-float-format*)))
                  (sexp-config:sexp-config-error () nil)))
           (fail "a number")))
      (:boolean
       (cond
         ((member value '(t :true))
          ':true)
         ((member value '(nil :false))
          ':false)
         ((and (stringp value) (string-equal value "true"))
          ':true)
         ((and (stringp value) (string-equal value "false"))
          ':false)
         (t
          (fail "true or false"))))
      (:instant
       (cond
         ((eq (term-type-of value) ':instant)
          value)
         ((and (stringp value) (parse-instant value))
          (make-instant (parse-instant value)))
         (t
          (fail "an ISO-8601 instant with a zone, such as 2026-10-22T13:00:00+02:00"))))
      (:date
       (cond
         ((eq (term-type-of value) ':date)
          value)
         ((and (stringp value) (parse-date value))
          (list :date value))
         (t
          (fail "a date such as 2026-10-22"))))
      (:duration
       (cond
         ((eq (term-type-of value) ':duration)
          value)
         ((parse-duration value)
          (list :duration (parse-duration value)))
         (t
          (fail "a duration in seconds or ISO-8601 text such as PT30M"))))
      (:quantity
       (let* ((magnitude
                (cond
                  ((eq (term-type-of value) ':quantity)
                   (second value))
                  ((hash-table-p value)
                   (term--number (gethash "magnitude" value)))
                  ((and (proper-list-p value) (= (length value) 2))
                   (term--number (first value)))))
              (unit
                (cond
                  ((eq (term-type-of value) ':quantity)
                   (third value))
                  ((hash-table-p value)
                   (gethash "unit" value))
                  ((and (proper-list-p value) (= (length value) 2))
                   (second value)))))
         (unless (and magnitude (unit-dimension unit))
           (fail "a quantity such as {\"magnitude\": 30, \"unit\": \"km\"} with a known unit"))
         (list :quantity magnitude unit))))))


;;;; -- Comparison --

(-> term--quantity-base (list) rational)
(defun term--quantity-base (term)
  "Return quantity TERM's magnitude in its dimension's base unit."
  (* (second term) (unit-factor (third term))))

(-> term-comparable-key (t) (values t t))
(defun term-comparable-key (term)
  "Return TERM's ordering class and a real number or string ordering it.

Terms compare only within one class: numbers, one quantity dimension,
instants, dates, durations, or strings."
  (ecase (term-type-of term)
    (:number
     (values ':number term))
    (:string
     (values ':string term))
    (:boolean
     (values ':boolean (if (eq term :true) 1 0)))
    (:instant
     (values ':instant (instant-time term)))
    (:date
     (values ':date (date-universal-time (second term))))
    (:duration
     (values ':duration (second term)))
    (:quantity
     (values (list :quantity (unit-dimension (third term)))
             (term--quantity-base term)))))

(-> term-compare (t t) (integer -1 1))
(defun term-compare (left right)
  "Return -1, 0, or 1 ordering LEFT against RIGHT.

Signal DATALISP-ERROR when the terms belong to different ordering classes."
  (multiple-value-bind (left-class left-key) (term-comparable-key left)
    (multiple-value-bind (right-class right-key) (term-comparable-key right)
      (unless (equal left-class right-class)
        (datalisp--fail ':incomparable (list left right)
                         "Cannot compare ~A with ~A."
                         (term-display left)
                         (term-display right)))
      (cond
        ((stringp left-key)
         (cond ((string< left-key right-key)
                -1)
               ((string= left-key right-key)
                0)
               (t
                1)))
        ((< left-key right-key)
         -1)
        ((= left-key right-key)
         0)
        (t
         1)))))

(-> term= (t t) boolean)
(defun term= (left right)
  "Return true when LEFT and RIGHT denote the same value.

Quantities in different units of one dimension are equal when their base
magnitudes are; terms of different classes are never equal."
  (and (handler-case (zerop (term-compare left right))
         (datalisp-error () nil))
       t))


;;;; -- Presentation --

(-> term--format-number (rational) string)
(defun term--format-number (number)
  "Return NUMBER as an integer or a decimal rounded to six places."
  (if (integerp number)
      (format nil "~D" number)
      (let ((text (format nil "~,6F" (float number 1d0))))
        (string-right-trim "." (string-right-trim "0" text)))))

(-> term-display (t) string)
(defun term-display (term)
  "Return TERM as short text for people."
  (case (term-type-of term)
    (:string
     term)
    (:number
     (term--format-number term))
    (:boolean
     (if (eq term :true) "true" "false"))
    (:instant
     (let ((text (second term)))
       (if (string= (subseq text 16 19) ":00")
           (format nil "~A ~A UTC" (subseq text 0 10) (subseq text 11 16))
           (format nil "~A ~A UTC" (subseq text 0 10) (subseq text 11 19)))))
    (:date
     (second term))
    (:duration
     (format-duration (second term)))
    (:quantity
     (format nil "~A ~A" (term--format-number (second term)) (third term)))
    (otherwise
     (format nil "~S" term))))
