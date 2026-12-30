import Mathlib.Control.Traversable.Basic
import Mathlib.Control.Applicative
import Mathlib.Data.Fintype.Defs

open Std (Asymm)
open Functor (map)
open Traversable (traverse)

namespace Formula

inductive Op : Type where
  | Both : Op
  | Either : Op
  | Implies : Op
  | Equivalent : Op
  deriving DecidableEq

namespace Op

open Op

inductive lt : Op → Op → Prop
  | BothLTEither : lt Both Either
  | BothLTImplies : lt Both Implies
  | BothLTEquivalent : lt Both Equivalent
  | EitherLTImplies : lt Either Implies
  | EitherLTEquivalent : lt Either Equivalent
  | ImpliesLTEquivalent : lt Implies Equivalent

instance : Fintype Op where
  elems := {val := {Both, Either, Implies, Equivalent}, nodup := by simp}
  complete x := by cases x <;> simp

instance : LT Op where
  lt := Op.lt

instance instDecidableLT : DecidableLT Op
  | Both, Both => isFalse nofun
  | Both, Either => isTrue Op.lt.BothLTEither
  | Both, Implies => isTrue Op.lt.BothLTImplies
  | Both, Equivalent => isTrue Op.lt.BothLTEquivalent
  | Either, Both => isFalse nofun
  | Either, Either => isFalse nofun
  | Either, Implies => isTrue Op.lt.EitherLTImplies
  | Either, Equivalent => isTrue Op.lt.EitherLTEquivalent
  | Implies, Both => isFalse nofun
  | Implies, Either => isFalse nofun
  | Implies, Implies => isFalse nofun
  | Implies, Equivalent => isTrue Op.lt.ImpliesLTEquivalent
  | Equivalent, Both => isFalse nofun
  | Equivalent, Either => isFalse nofun
  | Equivalent, Implies => isFalse nofun
  | Equivalent, Equivalent => isFalse nofun

instance : LE Op where
  le x y := ¬y < x

instance instDecidableLE : DecidableLE Op
  | x, y =>
    match instDecidableLT y x with
    | isTrue h => isFalse (fun h' => h' h)
    | isFalse h => isTrue h

theorem lt_antisymm : ∀ x y : Op, x < y → ¬y < x := by decide

instance instLinearOrder : LinearOrder Op where
  toDecidableLE := instDecidableLE
  lt_iff_le_not_ge := by decide
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
  le_total := by decide

end Op

end Formula

open Formula (Op)
open Formula.Op (Both Either Implies Equivalent)

inductive Formula (p : Type) : Type where
  | Pure : p → Formula p
  | Not : Formula p → Formula p
  | Bin : Op → Formula p → Formula p → Formula p
  deriving DecidableEq

namespace Formula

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

inductive lt {p : Type} [LT p] : Formula p → Formula p → Prop
  | pureLTpure {x y : p} : x < y → lt (Pure x) (Pure y)
  | pureLTnot {x : p} {y : Formula p} : lt (Pure x) (~ y)
  | pureLTbin {x : p} {y z : Formula p} {o : Op} : lt (Pure x) (Bin o y z)
  | notLTnot {x y : Formula p} : lt x y → lt (~ x) (~ y)
  | notLTbin {x y z : Formula p} {o : Op} : lt (~ x) (Bin o y z)
  | binLTbinRight {x y z : Formula p} {o : Op} : lt y z → lt (Bin o x y) (Bin o x z)
  | binLTbinLeft {w x y z : Formula p} {o : Op} : lt w y → lt (Bin o w x) (Bin o y z)
  | binLTbinOp {w x y z : Formula p} {n o : Op} : n < o → lt (Bin n w x) (Bin o y z)

instance {p : Type} [LT p] : LT (Formula p) where
  lt := lt

instance instDecidableLT {p : Type} [LT p] [DecidableLT p] [DecidableEq p]
  : DecidableLT (Formula p)
    | Pure x, Pure y =>
      if h₁ : x < y then
        isTrue <| lt.pureLTpure h₁
      else by
        apply isFalse
        intro h₂
        match h₂ with
        | lt.pureLTpure h₁' => exact h₁ h₁'
    | Pure _, ~ _ => isTrue lt.pureLTnot
    | Pure _, Bin _ _ _ => isTrue lt.pureLTbin
    | ~ _, Pure _ => isFalse nofun
    | ~ x, ~ y =>
      match instDecidableLT x y with
      | isTrue h => isTrue <| lt.notLTnot h
      | isFalse h₁ => by
        apply isFalse
        intro h₂
        match h₂ with
        | lt.notLTnot h₁' => exact h₁ h₁'
    | ~ _, Bin _ _ _ => isTrue lt.notLTbin
    | Bin _ _ _, Pure _ => isFalse nofun
    | Bin _ _ _, ~ _ => isFalse nofun
    | Bin n w x, Bin o y z =>
      if h₁ : n < o then
        isTrue <| lt.binLTbinOp h₁
      else if h₂ : n = o then
        match instDecidableLT w y with
        | isTrue h₃ => by
          subst h₂
          exact isTrue <| lt.binLTbinLeft h₃
        | isFalse h₃ =>
          if h₄ : w = y then
            match instDecidableLT x z with
            | isTrue h₅ => by
              subst h₂
              subst h₄
              exact isTrue <| lt.binLTbinRight h₅
            | isFalse h₅ => isFalse <| fun h₆ =>
              match h₆ with
              | lt.binLTbinOp h₁' => h₁ h₁'
              | lt.binLTbinLeft h₃' => h₃ h₃'
              | lt.binLTbinRight h₅' => h₅ h₅'
          else isFalse <| fun h₅ =>
            match h₅ with
            | lt.binLTbinOp h₁' => h₁ h₁'
            | lt.binLTbinLeft h₃' => h₃ h₃'
            | lt.binLTbinRight _ => h₄ rfl
      else isFalse <| fun h₃ =>
        match h₃ with
        | lt.binLTbinOp h₁' => h₁ h₁'
        | lt.binLTbinLeft _ => h₂ rfl
        | lt.binLTbinRight _ => h₂ rfl

instance {p : Type} [LT p] : LE (Formula p) where
  le x y := ¬y < x

instance instDecidableLE {p : Type} [LT p] [DecidableLT p] [DecidableEq p]
  : DecidableLE (Formula p)
    | x, y =>
      match instDecidableLT y x with
      | isTrue h => isFalse (fun h' => h' h)
      | isFalse h => isTrue h

theorem lt_antisymm {p : Type} [LT p] [h : Asymm fun (x1 x2 : p) => x1 < x2]
  : ∀ x y : Formula p, x < y → ¬y < x
    | Pure _, Pure _, lt.pureLTpure h₁ => fun h₂ =>
      match h₂ with
      | lt.pureLTpure h₁' => h.asymm _ _ h₁ h₁'
    | Pure _, ~ _, _ => nofun
    | Pure _, Bin _ _ _, _ => nofun
    | ~ _, ~ _, lt.notLTnot h₁ => fun h₂ =>
      match h₂ with
      | lt.notLTnot h₁' => lt_antisymm _ _ h₁ h₁'
    | ~ _, Bin _ _ _, _ => nofun
    | Bin _ _ _, Bin _ _ _, h₁ => fun h₂ =>
      match h₁, h₂ with
      | lt.binLTbinRight h₃, lt.binLTbinRight h₄ => lt_antisymm _ _ h₃ h₄
      | lt.binLTbinRight h₃, lt.binLTbinLeft h₄ => lt_antisymm _ _ h₄ h₄
      | lt.binLTbinRight h₃, lt.binLTbinOp h₄ => Op.lt_antisymm _ _ h₄ h₄
      | lt.binLTbinLeft h₃, lt.binLTbinRight h₄ => lt_antisymm _ _ h₃ h₃
      | lt.binLTbinLeft h₃, lt.binLTbinLeft h₄ => lt_antisymm _ _ h₃ h₄
      | lt.binLTbinLeft h₃, lt.binLTbinOp h₄ => Op.lt_antisymm _ _ h₄ h₄
      | lt.binLTbinOp h₃, lt.binLTbinRight h₄ => Op.lt_antisymm _ _ h₃ h₃
      | lt.binLTbinOp h₃, lt.binLTbinLeft h₄ => Op.lt_antisymm _ _ h₃ h₃
      | lt.binLTbinOp h₃, lt.binLTbinOp h₄ => Op.lt_antisymm _ _ h₃ h₄

theorem lt_trichotomy {p : Type} [LinearOrder p] (x y : Formula p) :
  x < y ∨ x = y ∨ y < x := by
    induction x generalizing y with
    | Pure x => match y with
      | Pure y =>
        obtain xLTy | xEQy | yLTx := Std.lt_trichotomy x y
        · left
          exact lt.pureLTpure xLTy
        · simp[xEQy]
        · right
          right
          exact lt.pureLTpure yLTx
      | ~ _ => left ; exact lt.pureLTnot
      | Bin _ _ _ => left ; exact lt.pureLTbin
    | Not x ih => match y with
      | Pure _ => right ; right ; exact lt.pureLTnot
      | Not y =>
        obtain xLTy | xEQy | yLTx := ih y
        · left
          exact lt.notLTnot xLTy
        · simp[xEQy]
        · right
          right
          exact lt.notLTnot yLTx
      | Bin _ _ _ => left ; exact lt.notLTbin
    | Bin o l r ihl ihr => match y with
      | Pure _ => right ; right ; exact lt.pureLTbin
      | Not _ => right ; right ; exact lt.notLTbin
      | Bin n k s =>
        obtain oLTn | oEQn | nLTo := Std.lt_trichotomy o n
        · left
          exact lt.binLTbinOp oLTn
        · subst oEQn
          obtain lLTk | lEQk | kLTl := ihl k
          · left
            exact lt.binLTbinLeft lLTk
          · subst lEQk
            obtain rLTs | rEQs | sLTr := ihr s
            · left
              exact lt.binLTbinRight rLTs
            · simp[rEQs]
            · right
              right
              exact lt.binLTbinRight sLTr
          · right
            right
            exact lt.binLTbinLeft kLTl
        · right
          right
          exact lt.binLTbinOp nLTo

instance instLinearOrder {p : Type} [LinearOrder p]
  : LinearOrder (Formula p) where
    toDecidableLE := instDecidableLE

    lt_iff_le_not_ge x y := by
      constructor
      · exact fun h => ⟨lt_antisymm _ _ h, fun h' => h' h⟩
      · intro ⟨h₁, h₂⟩
        rw[← @Classical.not_not (x < y)]
        exact h₂

    le_refl
    | Pure x => fun pxLTpx => match pxLTpx with
      | lt.pureLTpure xLTx => by simp at xLTx
    | ~ x => fun nxLTnx => match nxLTnx with
      | lt.notLTnot xLTx => lt_antisymm x x xLTx xLTx
    | Bin o x y => fun h => match h with
      | lt.binLTbinOp oLTo => by simp at oLTo
      | lt.binLTbinLeft xLTx => lt_antisymm x x xLTx xLTx
      | lt.binLTbinRight yLTy => lt_antisymm y y yLTy yLTy

    le_trans x y z xLEy yLEz := fun zLTx => by
      induction zLTx generalizing y with
      | pureLTpure =>
        rename_i c a cLTa
        match y with
        | Pure b =>
          have ⟨cLEa, aNLEc⟩ := lt_iff_le_not_ge.mp cLTa
          obtain aLEb | bLEa := le_total a b
          · have cLEb := le_trans cLEa aLEb
            apply yLEz ∘ lt.pureLTpure
            rw[lt_iff_le_not_ge]
            refine ⟨cLEb, ?_⟩
            intro bLEc
            cases le_antisymm cLEb bLEc
            exact aNLEc aLEb
          · apply xLEy ∘ lt.pureLTpure
            rw[lt_iff_le_not_ge]
            refine ⟨bLEa, ?_⟩
            intro aLEb
            cases le_antisymm aLEb bLEa
            exact yLEz <| lt.pureLTpure cLTa
        | ~ _ => exact yLEz lt.pureLTnot
        | Bin _ _ _ => exact yLEz lt.pureLTbin
      | pureLTnot => match y with
        | Pure _ => exact xLEy lt.pureLTnot
        | ~ _ => exact yLEz lt.pureLTnot
        | Bin _ _ _ => exact yLEz lt.pureLTbin
      | pureLTbin => match y with
        | Pure _ => exact xLEy lt.pureLTbin
        | ~ _ => exact yLEz lt.pureLTnot
        | Bin _ _ _ => exact yLEz lt.pureLTbin
      | notLTnot =>
        rename_i c a cLTa ih
        match y with
        | Pure _ => exact xLEy lt.pureLTnot
        | ~ b => exact ih b (xLEy ∘ lt.notLTnot) (yLEz ∘ lt.notLTnot)
        | Bin _ _ _ => exact yLEz lt.notLTbin
      | notLTbin => match y with
        | Pure _ => exact xLEy lt.pureLTbin
        | ~ _ => exact xLEy lt.notLTbin
        | Bin _ _ _ => exact yLEz lt.notLTbin
      | binLTbinOp =>
        rename_i o m oLTm
        match y with
        | Pure _ => exact xLEy lt.pureLTbin
        | ~ _ => exact xLEy lt.notLTbin
        | Bin n _ _ =>
          have ⟨oLEm, mNLEo⟩ := lt_iff_le_not_ge.mp oLTm
          obtain mLEn | nLEm := le_total m n
          · have oLEn := le_trans oLEm mLEn
            apply yLEz ∘ lt.binLTbinOp
            rw[lt_iff_le_not_ge]
            refine ⟨oLEn, ?_⟩
            intro nLEo
            cases le_antisymm oLEn nLEo
            exact mNLEo mLEn
          · apply xLEy ∘ lt.binLTbinOp
            rw[lt_iff_le_not_ge]
            refine ⟨nLEm, ?_⟩
            intro mLEn
            cases le_antisymm mLEn nLEm
            exact yLEz <| lt.binLTbinOp oLTm
      | binLTbinLeft =>
        rename_i c _ a _ o cLTa ih
        match y with
        | Pure _ => exact xLEy lt.pureLTbin
        | ~ _ => exact xLEy lt.notLTbin
        | Bin n b _ =>
          obtain nLTo | nEQo | oLTn := Std.lt_trichotomy n o
          · exact xLEy <| lt.binLTbinOp nLTo
          · subst nEQo
            exact ih b (xLEy ∘ lt.binLTbinLeft) (yLEz ∘ lt.binLTbinLeft)
          · exact yLEz <| lt.binLTbinOp oLTn
      | binLTbinRight =>
        rename_i l c a o cLTa ih
        match y with
        | Pure _ => exact xLEy lt.pureLTbin
        | ~ _ => exact xLEy lt.notLTbin
        | Bin n k b =>
          obtain nLTo | nEQo | oLTn := Std.lt_trichotomy n o
          · exact xLEy <| lt.binLTbinOp nLTo
          · subst nEQo
            obtain lLTk | lEQk | kLTl := lt_trichotomy l k
            · exact yLEz <| lt.binLTbinLeft lLTk
            · subst lEQk
              exact ih b (xLEy ∘ lt.binLTbinRight) (yLEz ∘ lt.binLTbinRight)
            · exact xLEy <| lt.binLTbinLeft kLTl
          · exact yLEz <| lt.binLTbinOp oLTn

    le_antisymm x y xLEy yLEx := by
      induction x generalizing y <;> cases y
      · rename_i a b
        obtain aLTb | aEQb | bLTa := Std.lt_trichotomy a b
        · cases yLEx <| lt.pureLTpure aLTb
        · rw[aEQb]
        · cases xLEy <| lt.pureLTpure bLTa
      · cases yLEx lt.pureLTnot
      · cases yLEx lt.pureLTbin
      · cases xLEy lt.pureLTnot
      · rename_i a ih b
        rw[ih b (xLEy ∘ lt.notLTnot) (yLEx ∘ lt.notLTnot)]
      · cases yLEx lt.notLTbin
      · cases xLEy lt.pureLTbin
      · cases xLEy lt.notLTbin
      · rename_i o l r ihl ihr n k s
        cases Op.instLinearOrder.le_antisymm o n
          (xLEy ∘ lt.binLTbinOp)
          (yLEx ∘ lt.binLTbinOp)
        cases ihl k (xLEy ∘ lt.binLTbinLeft) (yLEx ∘ lt.binLTbinLeft)
        cases ihr s (xLEy ∘ lt.binLTbinRight) (yLEx ∘ lt.binLTbinRight)
        rfl

    le_total
    | Pure x, Pure y => by
      obtain xLEy | yLEx := le_total x y
      · left
        intro pyLTpx
        match pyLTpx with
        | lt.pureLTpure yLTx =>
          rw[lt_iff_le_not_ge] at yLTx
          exact yLTx.2 xLEy
      · right
        intro pxLTpy
        match pxLTpy with
        | lt.pureLTpure xLTy =>
          rw[lt_iff_le_not_ge] at xLTy
          exact xLTy.2 yLEx
    | Pure _, ~ _ => by left ; nofun
    | Pure _, Bin _ _ _ => by left ; nofun
    | ~ _, Pure _ => by right ; nofun
    | ~ x, ~ y => by
      change ¬ ~ y < ~ x ∨ ¬ ~ x < ~ y
      rw[← Classical.not_and_iff_not_or_not]
      intro ⟨h₁, h₂⟩
      match h₁, h₂ with
      | lt.notLTnot yLTx, lt.notLTnot xLTy =>
        exact lt_antisymm x y xLTy yLTx
    | ~ _, Bin _ _ _ => by left ; nofun
    | Bin _ _ _, Pure _ => by right ; nofun
    | Bin _ _ _, ~ _ => by right ; nofun
    | Bin o l r, Bin n k s => by
      change ¬Bin n k s < Bin o l r ∨ ¬Bin o l r < Bin n k s
      rw[← Classical.not_and_iff_not_or_not]
      intro ⟨h₁, h₂⟩
      match h₁, h₂ with
      | lt.binLTbinOp nLTo, lt.binLTbinOp oLTn =>
        exact Op.lt_antisymm n o nLTo oLTn
      | lt.binLTbinOp oLTo, lt.binLTbinLeft _ => cases oLTo
      | lt.binLTbinOp oLTo, lt.binLTbinRight _ => cases oLTo
      | lt.binLTbinLeft _, lt.binLTbinOp oLTo => cases oLTo
      | lt.binLTbinLeft kLTl, lt.binLTbinLeft lLTk =>
        exact lt_antisymm l k lLTk kLTl
      | lt.binLTbinLeft lLTl, lt.binLTbinRight _ =>
        exact lt_antisymm l l lLTl lLTl
      | lt.binLTbinRight _, lt.binLTbinOp oLTo => cases oLTo
      | lt.binLTbinRight _, lt.binLTbinLeft lLTl =>
        exact lt_antisymm l l lLTl lLTl
      | lt.binLTbinRight sLTr, lt.binLTbinRight rLTs =>
        exact lt_antisymm r s rLTs sLTr

-- TODO repr


end Formula
