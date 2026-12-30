import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Algebra.Module.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.ReduceModChar

set_option autoImplicit false

namespace Separation

def Free {α β : Type*} (n : ℕ) (R : α → β → Prop) : Prop :=
  ∀ x : Fin n → α, ∀ y : Fin n → β, Function.Injective x → Function.Injective y →
    (∀ i j, R (x i) (y j)) → False

def joinR {α : Type*} (C D : α → α → Prop) (x : α) (y : α ⊕ α) : Prop :=
  Sum.elim (C x) (D x) y

abbrev V (k : Type*) := (k × k) × (k × k)

variable {k : Type*} [Field k]

def nm (δ x y : k) : k := x ^ 2 + x * y + δ * y ^ 2
def Good (δ : k) : Prop := ∀ x y, nm δ x y = 0 → x = 0 ∧ y = 0

def Q (δ : k) (x : V k) : k :=
  nm δ x.1.1 x.2.2 + x.1.2 * (x.2.1 + x.2.2)

def B (x y : V k) : k :=
  x.1.1 * y.2.2 + x.2.2 * y.1.1 + x.1.2 * (y.2.1 + y.2.2) + (x.2.1 + x.2.2) * y.1.2

def H (δ : k) (x y : V k) : k :=
  x.1.1 * y.2.1 + x.2.1 * y.1.1 + δ * (x.1.2 * y.2.2 + x.2.2 * y.1.2)

def J (δ : k) (x : V k) : V k :=
  ((δ * x.1.2, x.1.1 + x.1.2), (δ * x.2.2, x.2.1 + x.2.2))

def N (δ : k) (x y : V k) : k := nm δ (H δ x y) (B x y)

def Null (δ : k) (x : V k) : Prop := x ≠ 0 ∧ Q δ x = 0
abbrev Cone (δ : k) := {x : V k // Null δ x}
def traceTest (δ : k) (x y : Cone δ) : Prop := B x.val y.val = 1
def normTest (δ : k) (x y : Cone δ) : Prop := N δ x.val y.val = 1

end Separation
