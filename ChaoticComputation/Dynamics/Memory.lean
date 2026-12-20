structure Entry (R : Type) where
  rule : R
  strength : Nat
  growth : Nat   -- added each step the rule is used
  retain : Nat   -- percent of strength kept each step (0 to 100)
  deriving Repr

structure Memory (R : Type) where
  capacity : Nat
  entries : List (Entry R)
  deriving Repr

def Entry.decay {R : Type} (e : Entry R) : Entry R :=
  { e with strength := e.strength * e.retain / 100 }

def Entry.reinforce {R : Type} (e : Entry R) : Entry R :=
  { e with strength := e.strength + e.growth }

def Memory.step {R : Type} [DecidableEq R] (m : Memory R) (used : List R) : Memory R :=
  let updated := m.entries.map fun e =>
    let e := e.decay
    if e.rule ∈ used then e.reinforce else e
  { m with entries := updated.filter (fun e => e.strength > 0) }
