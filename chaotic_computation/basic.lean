inductive tribool where
  | false
  | true
  | both
  deriving Repr, DecidableEq

def tribool.not : tribool → tribool
  | .false => .true
  | .true => .false
  | .both => .both

def tribool.and : tribool → tribool → tribool
  | .false, _ => .false
  | _, .false => .false
  | .both, _ => .both
  | _, .both => .both
  | .true, .true => .true

def tribool.or : tribool → tribool → tribool
  | .true, _ => .true
  | _, .true => .true
  | .both, _ => .both
  | _, .both => .both
  | .false, .false => .false

inductive formula (α : Type) where
  | atom : α → formula α
  | not : formula α → formula α
  | and : formula α → formula α → formula α
  | or : formula α → formula α → formula α
  | imp : formula α → formula α → formula α
  deriving Repr, DecidableEq
