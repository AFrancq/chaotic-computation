inductive Tribool where
  | false
  | true
  | both
  deriving Repr, DecidableEq

def Tribool.not : Tribool → Tribool
  | .false => .true
  | .true => .false
  | .both => .both

def Tribool.and : Tribool → Tribool → Tribool
  | .false, _ => .false
  | _, .false => .false
  | .both, _ => .both
  | _, .both => .both
  | .true, .true => .true

def Tribool.or : Tribool → Tribool → Tribool
  | .true, _ => .true
  | _, .true => .true
  | .both, _ => .both
  | _, .both => .both
  | .false, .false => .false
