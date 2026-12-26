inductive Formula (p : Type) : Type where
  | Pure : p → Formula p
  | Not : Formula p → Formula p
  | And : Formula p → Formula p → Formula p
  | Or : Formula p → Formula p → Formula p
  | Implies : Formula p → Formula p → Formula p
  | Equivalent : Formula p → Formula p → Formula p

namespace Formula

def map {p q : Type} : (p → q) → Formula p → Formula q
  | f, Pure x => Pure <| f x
  | f, Not x => Not <| map f x
  | f, And x y => And (map f x) (map f y)
  | f, Or x y => Or (map f x) (map f y)
  | f, Implies x y => Implies (map f x) (map f y)
  | f, Equivalent x y => Equivalent (map f x) (map f y)

def bind {p q : Type} : Formula p → (p → Formula q) → Formula q
  | Pure x, f => f x
  | Not x, f => Not <| bind x f
  | And x y, f => And (bind x f) (bind y f)
  | Or x y, f => Or (bind x f) (bind y f)
  | Implies x y, f => Implies (bind x f) (bind y f)
  | Equivalent x y, f => Equivalent (bind x f) (bind y f)

instance : Monad Formula where
  map := Formula.map
  pure := Formula.Pure
  bind := Formula.bind

instance : LawfulMonad Formula := LawfulMonad.mk'
  (id_map := by
    intro p x
    induction x with
    | Pure x => rfl
    | Not x =>
      change Not (id <$> x) = _
      rename_i hx
      rw[hx]
    | And x y =>
      change And (id <$> x) (id <$> y) = _
      rename_i hx hy
      rw[hx, hy]
    | Or x y =>
      change Or (id <$> x) (id <$> y) = _
      rename_i hx hy
      rw[hx, hy]
    | Implies x y =>
      change Implies (id <$> x) (id <$> y) = _
      rename_i hx hy
      rw[hx, hy]
    | Equivalent x y =>
      change Equivalent (id <$> x) (id <$> y) = _
      rename_i hx hy
      rw[hx, hy]
  )
  (pure_bind := by
    intro p q x f
    rfl
  )
  (bind_assoc := by
    intro p q r x f g
    induction x with
    | Pure x => rfl
    | Not x =>
      change Not (x >>= f >>= g) = Not (x >>= _)
      rename_i hx
      rw[hx]
    | And x y =>
      change And (x >>= f >>= g) (y >>= f >>= g) = And (x >>= _) (y >>= _)
      rename_i hx hy
      rw[hx, hy]
    | Or x y =>
      change Or (x >>= f >>= g) (y >>= f >>= g) = Or (x >>= _) (y >>= _)
      rename_i hx hy
      rw[hx, hy]
    | Implies x y =>
      change Implies (x >>= f >>= g) (y >>= f >>= g) =
        Implies (x >>= _) (y >>= _)
      rename_i hx hy
      rw[hx, hy]
    | Equivalent x y =>
      change Equivalent (x >>= f >>= g) (y >>= f >>= g) =
        Equivalent (x >>= _) (y >>= _)
      rename_i hx hy
      rw[hx, hy]
  )
  (bind_pure_comp := by
    intro p q f x
    induction x with
    | Pure x => rfl
    | Not x =>
      change Not (x >>= _) = Not (f <$> x)
      rename_i hx
      rw[hx]
    | And x y =>
      change And (x >>= _) (y >>= _) = And (f <$> x) (f <$> y)
      rename_i hx hy
      rw[hx, hy]
    | Or x y =>
      change Or (x >>= _) (y >>= _) = Or (f <$> x) (f <$> y)
      rename_i hx hy
      rw[hx, hy]
    | Implies x y =>
      change Implies (x >>= _) (y >>= _) = Implies (f <$> x) (f <$> y)
      rename_i hx hy
      rw[hx, hy]
    | Equivalent x y =>
      change Equivalent (x >>= _) (y >>= _) = Equivalent (f <$> x) (f <$> y)
      rename_i hx hy
      rw[hx, hy]
  )
