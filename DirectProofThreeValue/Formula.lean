import Mathlib.Control.Traversable.Basic
import Mathlib.Control.Applicative

open Std
open Functor (map)
open Traversable (traverse)

namespace Formula

inductive Op : Type where
  | Both : Op
  | Either : Op
  | Implies : Op
  | Equivalent : Op
  deriving DecidableEq

end Formula

inductive Formula (p : Type) : Type where
  | Pure : p → Formula p
  | Not : Formula p → Formula p
  | Bin : Formula.Op → Formula p → Formula p → Formula p
  deriving DecidableEq

namespace Formula

open Op

prefix:110 " ~ " => Not
infix:120 " ⋀ " => Bin Both
infix:120 " ⋁ " => Bin Either
infix:120 " ⇒ " => Bin Implies
infix:120 " ⇔ " => Bin Equivalent

def _map {p q : Type} : (p → q) → Formula p → Formula q
  | f, Pure x => Pure <| f x
  | f, ~ x => ~ _map f x
  | f, Bin o x y => Bin o (_map f x) (_map f y)

def _bind {p q : Type} : Formula p → (p → Formula q) → Formula q
  | Pure x, f => f x
  | ~ x, f => ~ _bind x f
  | Bin o x y, f => Bin o (_bind x f) (_bind y f)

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
    | Bin o x y hx hy =>
      change Bin o (id <$> x) (id <$> y) = _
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
    | Bin o x y hx hy =>
      change Bin o (x >>= f >>= g) (y >>= f >>= g) = Bin o (x >>= _) (y >>= _)
      rw[hx, hy]
  )
  (bind_pure_comp := by
    intro p q f x
    induction x with
    | Pure x => rfl
    | Not x hx =>
      change ~ (x >>= _) = ~ (f <$> x)
      rw[hx]
    | Bin o x y hx hy =>
      change Bin o (x >>= _) (y >>= _) = Bin o (f <$> x) (f <$> y)
      rw[hx, hy]
  )

def _traverse {m : Type → Type} [Applicative m] {p q : Type} :
  (p → m q) → Formula p → m (Formula q)
  | f, Pure x => Pure <$> f x
  | f, ~ x => Not <$> _traverse f x
  | f, Bin o x y => Bin o <$> _traverse f x <*> _traverse f y

instance : Traversable Formula where
  traverse := Formula._traverse

instance : LawfulTraversable Formula where
  id_traverse x := by
    induction x with
    | Pure x => rfl
    | Not x hx =>
      change Not <$> traverse (pure (f := Id)) x = _
      rw[hx, map_pure]
    | Bin o x y hx hy =>
      change Bin o <$> traverse (pure (f := Id)) x <*> traverse pure y = _
      rw[hx, hy, map_pure, pure_seq, map_pure]
  comp_traverse f g x := by
    induction x with
    | Pure x =>
      change Pure <$> Functor.Comp.mk (f <$> g x) =
        Functor.Comp.mk (traverse f <$> Pure <$> g x)
      rw[Functor.Comp.map_mk, ← comp_map, ← comp_map]
      rfl
    | Not x hx =>
      change Not <$> traverse (Functor.Comp.mk ∘ map f ∘ g) x =
        Functor.Comp.mk (traverse f <$> Not <$> traverse g x)
      rw[hx, Functor.Comp.map_mk, ← comp_map, ← comp_map]
      rfl
    | Bin o x y hx hy =>
      change Bin o <$> traverse (Functor.Comp.mk ∘ map f ∘ g) x <*> traverse _ y =
        Functor.Comp.mk (traverse f <$> (Bin o <$> traverse g x <*> traverse g y))
      simp only
        [ hx
        , hy
        , Functor.Comp.map_mk
        , Comp.seq_mk
        , seq_map_assoc
        , map_seq
        , Functor.map_map
        ]
      rfl
  traverse_eq_map_id f x := by
    induction x with
    | Pure x =>
      change Pure <$> (pure (f := Id)) (f x) = pure (Pure <| f x)
      rw[map_pure]
    | Not x hx =>
      change Not <$> traverse ((pure (f := Id)) ∘ f) x = pure (~ (f <$> x))
      rw[hx, map_pure]
    | Bin o x y hx hy =>
      change
        Bin o <$> traverse ((pure (f := Id)) ∘ f) x <*> traverse (pure ∘ f) y
        = pure (Bin o (f <$> x) (f <$> y))
      simp only [hx, hy, map_pure, seq_pure]
  naturality η := by
    intro p q f x
    induction x with
    | Pure x =>
      change η (Pure <$> f x) = Pure <$> η (f x)
      rw[η.preserves_map]
    | Not x hx =>
      change η (Not <$> traverse f x) = Not <$> traverse (η.app q ∘ f) x
      rw[η.preserves_map, hx]
    | Bin o x y hx hy =>
      change
        η (Bin o <$> traverse f x <*> traverse f y)
        = Bin o <$> traverse (η.app q ∘ f) x <*> traverse (η.app q ∘ f) y
      rw[η.preserves_seq, η.preserves_map, hx, hy]

inductive Op._LT : Op → Op → Prop
  | BothLTEither : _LT Both Either
  | BothLTImplies : _LT Both Implies
  | BothLTEquivalent : _LT Both Equivalent
  | EitherLTImplies : _LT Either Implies
  | EitherLTEquivalent : _LT Either Equivalent
  | ImpliesLTEquivalent : _LT Implies Equivalent

instance : LT Op where
  lt := Op._LT

inductive _LT {p : Type} [LT p] : Formula p → Formula p → Prop
  | pureLTpure {x y : p} : x < y → _LT (Pure x) (Pure y)
  | pureLTnot {x : p} {y : Formula p} : _LT (Pure x) (~ y)
  | pureLTbin {x : p} {y z : Formula p} {o : Op} : _LT (Pure x) (Bin o y z)
  | notLTnot {x y : Formula p} : _LT x y → _LT (~ x) (~ y)
  | notLTbin {x y z : Formula p} {o : Op} : _LT (~ x) (Bin o y z)
  | binLTbinRight {x y z : Formula p} {o : Op} : _LT y z → _LT (Bin o x y) (Bin o x z)
  | binLTbinLeft {w x y z : Formula p} {o : Op} : _LT w y → _LT (Bin o w x) (Bin o y z)
  | binLTbinOp {w x y z : Formula p} {n o : Op} : n < o → _LT (Bin n w x) (Bin o y z)

instance {p : Type} [LT p] : LT (Formula p) where
  lt := _LT

instance : DecidableLT Op
  | Both, Both => isFalse nofun
  | Both, Either => isTrue Op._LT.BothLTEither
  | Both, Implies => isTrue Op._LT.BothLTImplies
  | Both, Equivalent => isTrue Op._LT.BothLTEquivalent
  | Either, Both => isFalse nofun
  | Either, Either => isFalse nofun
  | Either, Implies => isTrue Op._LT.EitherLTImplies
  | Either, Equivalent => isTrue Op._LT.EitherLTEquivalent
  | Implies, Both => isFalse nofun
  | Implies, Either => isFalse nofun
  | Implies, Implies => isFalse nofun
  | Implies, Equivalent => isTrue Op._LT.ImpliesLTEquivalent
  | Equivalent, Both => isFalse nofun
  | Equivalent, Either => isFalse nofun
  | Equivalent, Implies => isFalse nofun
  | Equivalent, Equivalent => isFalse nofun

instance instDecidableLT {p : Type} [LT p] [DecidableLT p] [DecidableEq p]
  : DecidableLT (Formula p)
    | Pure x, Pure y =>
      if h₁ : x < y then
        isTrue <| _LT.pureLTpure h₁
      else by
        apply isFalse
        intro h₂
        match h₂ with
        | _LT.pureLTpure h₁' => exact h₁ h₁'
    | Pure _, ~ _ => isTrue _LT.pureLTnot
    | Pure _, Bin _ _ _ => isTrue _LT.pureLTbin
    | ~ _, Pure _ => isFalse nofun
    | ~ x, ~ y =>
      match instDecidableLT x y with
      | isTrue h => isTrue <| _LT.notLTnot h
      | isFalse h₁ => by
        apply isFalse
        intro h₂
        match h₂ with
        | _LT.notLTnot h₁' => exact h₁ h₁'
    | ~ _, Bin _ _ _ => isTrue _LT.notLTbin
    | Bin _ _ _, Pure _ => isFalse nofun
    | Bin _ _ _, ~ _ => isFalse nofun
    | Bin n w x, Bin o y z =>
      if h₁ : n < o then
        isTrue <| _LT.binLTbinOp h₁
      else
        if h₂ : n = o then
          match instDecidableLT w y with
          | isTrue h₃ => by
            cases h₂
            exact isTrue <| _LT.binLTbinLeft h₃
          | isFalse h₃ =>
            if h₄ : w = y then
              match instDecidableLT x z with
              | isTrue h₅ => by
                cases h₂
                cases h₄
                exact isTrue <| _LT.binLTbinRight h₅
              | isFalse h₅ => by
                apply isFalse
                intro h₆
                match h₆ with
                | _LT.binLTbinOp h₁' => exact h₁ h₁'
                | _LT.binLTbinLeft h₃' => exact h₃ h₃'
                | _LT.binLTbinRight h₅' => exact h₅ h₅'
            else by
              apply isFalse
              intro h₅
              match h₅ with
              | _LT.binLTbinOp h₁' => exact h₁ h₁'
              | _LT.binLTbinLeft h₃' => exact h₃ h₃'
              | _LT.binLTbinRight _ => exact h₄ rfl
        else by
          apply isFalse
          intro h₃
          match h₃ with
          | _LT.binLTbinOp h₁' => exact h₁ h₁'
          | _LT.binLTbinLeft _ => exact h₂ rfl
          | _LT.binLTbinRight _ => exact h₂ rfl

-- instance : IsLinearOrder Op where
--   le_refl x := Op._LE.Refl
--   le_trans x y z := sorry
--   le_antisymm x y := by
--     cases x <;> cases y <;> simp
--   le_total := sorry

-- instance : IsLinearOrder (Formula p)

-- TODO le, linear order, decidable le, lawful lt, repr


end Formula
