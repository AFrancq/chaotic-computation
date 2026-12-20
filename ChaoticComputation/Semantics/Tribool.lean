/-!
# Truth values

The three labels an observer can give a statement: `true`, `false`, `both`.

There is deliberately no fourth value for "neither". When nothing about a
statement is present, the observer gives no reading at all (see
`Semantics/Interpretation.lean`), rather than a special value.

There are also deliberately no truth tables here. Values are read from what is
present, not computed from the values of parts.
-/

/-- The three readings a statement can get. -/
inductive Tribool where
  | false
  | true
  | both
  deriving Repr, DecidableEq
