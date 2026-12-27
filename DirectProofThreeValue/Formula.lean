import Mathlib.Control.Traversable.Basic

inductive Formula (p : Type) : Type where
  | Pure : p → Formula p
  | Not : Formula p → Formula p
  | And : Formula p → Formula p → Formula p
  | Or : Formula p → Formula p → Formula p
  | Implies : Formula p → Formula p → Formula p
  | Equivalent : Formula p → Formula p → Formula p

namespace Formula

prefix:110 " ~ " => Not
infix:120 " ⋀ " => And
infix:120 " ⋁ " => Or
infix:120 " ⇒ " => Implies
infix:120 " ⇔ " => Equivalent

def _map {p q : Type} : (p → q) → Formula p → Formula q
  | f, Pure x => Pure <| f x
  | f, ~ x => ~ _map f x
  | f, x ⋀ y => _map f x ⋀ _map f y
  | f, x ⋁ y => _map f x ⋁ _map f y
  | f, x ⇒ y => _map f x ⇒ _map f y
  | f, x ⇔ y => _map f x ⇔ _map f y

def _bind {p q : Type} : Formula p → (p → Formula q) → Formula q
  | Pure x, f => f x
  | ~ x, f => ~ _bind x f
  | x ⋀ y, f => _bind x f ⋀ _bind y f
  | x ⋁ y, f => _bind x f ⋁ _bind y f
  | x ⇒ y, f => _bind x f ⇒ _bind y f
  | x ⇔ y, f => _bind x f ⇔ _bind y f

instance : Monad Formula where
  map := Formula._map
  pure := Formula.Pure
  bind := Formula._bind

instance : LawfulMonad Formula := LawfulMonad.mk'
  (id_map := by
    intro p x
    induction x with
    | Pure x => rfl
    | Not x hx =>
      change ~ (id <$> x) = _
      rw[hx]
    | And x y hx hy =>
      change (id <$> x) ⋀ (id <$> y) = _
      rw[hx, hy]
    | Or x y hx hy =>
      change (id <$> x) ⋁ (id <$> y) = _
      rw[hx, hy]
    | Implies x y hx hy =>
      change (id <$> x) ⇒ (id <$> y) = _
      rw[hx, hy]
    | Equivalent x y hx hy =>
      change (id <$> x) ⇔ (id <$> y) = _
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
    | Not x hx =>
      change ~ (x >>= f >>= g) = ~ (x >>= _)
      rw[hx]
    | And x y hx hy =>
      change (x >>= f >>= g) ⋀ (y >>= f >>= g) = (x >>= _) ⋀ (y >>= _)
      rw[hx, hy]
    | Or x y hx hy =>
      change (x >>= f >>= g) ⋁ (y >>= f >>= g) = (x >>= _) ⋁ (y >>= _)
      rw[hx, hy]
    | Implies x y hx hy =>
      change (x >>= f >>= g) ⇒ (y >>= f >>= g) = (x >>= _) ⇒ (y >>= _)
      rw[hx, hy]
    | Equivalent x y hx hy =>
      change (x >>= f >>= g) ⇔ (y >>= f >>= g) = (x >>= _) ⇔ (y >>= _)
      rw[hx, hy]
  )
  (bind_pure_comp := by
    intro p q f x
    induction x with
    | Pure x => rfl
    | Not x hx =>
      change ~ (x >>= _) = ~ (f <$> x)
      rw[hx]
    | And x y hx hy =>
      change (x >>= _) ⋀ (y >>= _) = (f <$> x) ⋀ (f <$> y)
      rw[hx, hy]
    | Or x y hx hy =>
      change (x >>= _) ⋁ (y >>= _) = (f <$> x) ⋁ (f <$> y)
      rw[hx, hy]
    | Implies x y hx hy =>
      change (x >>= _) ⇒ (y >>= _) = (f <$> x) ⇒ (f <$> y)
      rw[hx, hy]
    | Equivalent x y hx hy =>
      change (x >>= _) ⇔ (y >>= _) = (f <$> x) ⇔ (f <$> y)
      rw[hx, hy]
  )

def _traverse {m : Type → Type} [Applicative m] {p q : Type} :
  (p → m q) → Formula p → m (Formula q)
  | f, Pure x => Pure <$> f x
  | f, ~ x => Not <$> _traverse f x
  | f, x ⋀ y => And <$> _traverse f x <*> _traverse f y
  | f, x ⋁ y => Or <$> _traverse f x <*> _traverse f y
  | f, x ⇒ y => Implies <$> _traverse f x <*> _traverse f y
  | f, x ⇔ y => Equivalent <$> _traverse f x <*> _traverse f y

instance : Traversable Formula where
  traverse := Formula._traverse

open Functor

instance : LawfulTraversable Formula where
  id_traverse := by
    intro p x
    induction x with
    | Pure x => rfl
    | Not x hx =>
      change Not <$> traverse (pure (f := Id)) x = _
      rw[hx, map_pure]
    | And x y hx hy =>
      change And <$> traverse (pure (f := Id)) x <*>
        Traversable.traverse pure y = _
      rw[hx, hy, map_pure, pure_seq, map_pure]
    | Or x y hx hy =>
      change Or <$> Traversable.traverse (pure (f := Id)) x <*>
        Traversable.traverse pure y = _
      rw[hx, hy, map_pure, pure_seq, map_pure]
    | Implies x y hx hy =>
      change Implies <$> Traversable.traverse (pure (f := Id)) x <*>
        Traversable.traverse pure y = _
      rw[hx, hy, map_pure, pure_seq, map_pure]
    | Equivalent x y hx hy =>
      change Equivalent <$> Traversable.traverse (pure (f := Id)) x <*>
        Traversable.traverse pure y = _
      rw[hx, hy, map_pure, pure_seq, map_pure]
  comp_traverse := by
    intro F G _ _ _ _ p q r f g x
    induction x with
    | Pure x =>
      change Pure <$> Comp.mk (f <$> g x) =
        Comp.mk (traverse f <$> Pure <$> g x)
      rw[Comp.map_mk, ← comp_map, ← comp_map]
      rfl
    | Not x hx =>
      change Not <$> traverse (Comp.mk ∘ map f ∘ g) x =
        Comp.mk (traverse f <$> Not <$> traverse g x)
      rw[hx, Comp.map_mk, ← comp_map, ← comp_map]
      rfl
    | And x y hx hy =>
      change And <$> traverse (Comp.mk ∘ map f ∘ g) x <*> traverse _ y =
        Comp.mk (traverse f <$> (And <$> traverse g x <*> traverse g y))
      rw[hx, hy, Comp.map_mk]
      change (· <*> ·) <$>
        ((And <$> ·) <$> traverse f <$> traverse g x) <*>
        (traverse f <$> traverse g y) =
        traverse f <$> (And <$> traverse g x <*> traverse g y)
      sorry
    | _ => sorry
  traverse_eq_map_id := sorry
  naturality := sorry

end Formula
