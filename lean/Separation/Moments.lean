import Separation.Base
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false
namespace Separation
open scoped BigOperators

variable {α β : Type*} [Fintype α] [Fintype β]
variable (R : α → β → Prop) [DecidableRel R]

def rowDegree (i : α) : ℕ := (Finset.univ.filter (R i)).card

def colDegree (j : β) : ℕ := (Finset.univ.filter (fun i => R i j)).card

def common (i x : α) : ℕ := (Finset.univ.filter (fun j => R i j ∧ R x j)).card

def edges : ℕ := ∑ i, rowDegree R i

omit [Fintype α] in
theorem common_self (i : α) : common R i i = rowDegree R i := by
  simp [common, rowDegree]

theorem edges_eq_sum_colDegree : edges R = ∑ j, colDegree R j := by
  simp only [edges, rowDegree, colDegree, Finset.card_filter]
  exact Finset.sum_comm

theorem sum_common_eq_sum_colDegree_sq :
    ∑ i, ∑ x, common R i x = ∑ j, (colDegree R j)^2 := by
  classical
  simp only [common, colDegree, Finset.card_filter]
  calc
    (∑ i : α, ∑ x : α, ∑ j : β, if R i j ∧ R x j then 1 else 0) =
        ∑ j : β, ∑ i : α, ∑ x : α, if R i j ∧ R x j then 1 else 0 := by
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset α)) (t := (Finset.univ : Finset β))]
    _ = ∑ j : β, (∑ i : α, if R i j then 1 else 0)^2 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_two, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro x _
      split_ifs <;> simp_all

end Separation
