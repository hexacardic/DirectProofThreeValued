import DirectProofThreeValue.Formula
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sort

structure Sequent (p : Type) : Type where
  antecedents : Finset (Formula p)
  consequent : Formula p
  deriving DecidableEq

namespace Sequent

infix:100 " ⊢ " => mk

def map {p q : Type} [DecidableEq q] : (p → q) → Sequent p → Sequent q
  | f, a ⊢ c => (a.image (f <$> ·)) ⊢ (f <$> c)

def substitute {p q : Type} [DecidableEq q] :
  (p → Formula q) → Sequent p → Sequent q
  | f, a ⊢ c => (a.image (· >>= f)) ⊢ (c >>= f)

instance {p : Type} [LinearOrder p] [Repr p] : Repr (Sequent p) where
  reprPrec
  | a ⊢ c, prec =>
    let _ : Std.ToFormat (Formula p) := ⟨repr⟩
    let f := if prec < 100 then id else Std.Format.paren
    let s : Std.Format :=
      if a = ∅ then "∅"
      else Std.Format.bracket "{"
        (Std.Format.joinSep a.sort ("," ++ Std.Format.line))
        "}"
    f <| s ++ " ⊢ " ++ Repr.reprPrec c 101

#eval ({pure "a"} ⊢ pure "b")

end Sequent
