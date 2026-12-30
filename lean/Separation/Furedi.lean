import Separation.Triples
import Separation.Moments
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false
namespace Separation
open scoped BigOperators

lemma cube_sum_bound {ι : Type*} (s : Finset ι) (g : ι → ℝ) (d t : ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (hs : (s.card : ℝ) ≤ t^3) (hc : ∑ i ∈ s, (g i)^3 ≤ d^3) :
    ∑ i ∈ s, g i ≤ t^2*d := by
  by_cases hd0 : d = 0
  · subst d
    have hz : ∀ i ∈ s, g i = 0 := by
      intro i hi
      have hle : (g i)^3 ≤ ∑ j ∈ s, (g j)^3 := Finset.single_le_sum (f := fun j => (g j)^3) (fun j hj => pow_nonneg (hg j hj) 3) hi
      have hgi := hg i hi
      exact (by have hh : (g i)^3 = 0 := le_antisymm (by simpa using hle.trans hc) (pow_nonneg hgi 3); simpa using hh)
    simp [Finset.sum_eq_zero hz]
  by_cases ht0 : t = 0
  · subst t
    have : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (by exact_mod_cast (by simpa using hs : (s.card : ℝ) ≤ 0)))
    simp [this]
  have hdt : 0 < 3*d^2*t := by positivity
  have hp : ∀ i ∈ s, 3*d^2*t*g i ≤ t^3*(g i)^3+2*d^3 := by
    intro i hi
    have hgi := hg i hi
    have hh := mul_nonneg (sq_nonneg (t*g i-d)) (show 0 ≤ t*g i+2*d by positivity)
    nlinarith only [hh]
  have hsum := Finset.sum_le_sum hp
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum
  have hc' := mul_le_mul_of_nonneg_left hc (show 0 ≤ t^3 by positivity)
  have hs' := mul_le_mul_of_nonneg_right hs (show 0 ≤ 2*d^3 by positivity)
  apply (mul_le_mul_iff_right₀ hdt).mp
  nlinarith only [hsum,hc',hs']

lemma quadratic_bound (E A B t : ℝ) (_hE : 0 ≤ E) (hB : 0 ≤ B) (_ht : 0 ≤ t)
    (hA : A = t^3) (hq : E^2 ≤ (1+t^2)*B*E + 2*B*A^2) :
    E ≤ B*t^2+2*t^4+B := by
  by_contra hn
  have he : B*(1+t^2)+2*t^4 < E := by linarith
  have h1 : 0 < E := lt_of_le_of_lt (by positivity) he
  have h2 : 0 < E-B*(1+t^2) := by nlinarith
  have h3 := mul_lt_mul_of_pos_right he h2
  have h4 := mul_lt_mul_of_pos_left (show 2*t^4 < E-B*(1+t^2) by linarith) h1
  rw [hA] at hq
  nlinarith [mul_nonneg (show 0 ≤ B by assumption) (show 0 ≤ t^4 by positivity)]

lemma row_common_bound {α β : Type*} [Fintype α] [Fintype β]
    (R : α → β → Prop) [DecidableRel R] (hf : Free 3 R) (i : α)
    (t : ℝ) (ht0 : 0 ≤ t) (ht : t^3 = (Fintype.card α : ℝ)) :
    (∑ x, (common R i x : ℝ)) ≤ (1+t^2)*(rowDegree R i : ℝ)+2*(Fintype.card α : ℝ) := by
  classical
  let s := (Finset.univ : Finset α).erase i
  let g : α → ℝ := fun x => ((common R i x - 2 : ℕ) : ℝ)
  have hcard : (s.card : ℝ) ≤ t^3 := by
    rw [ht]
    exact_mod_cast Finset.card_le_card (Finset.erase_subset i Finset.univ)
  have hcube : ∑ x ∈ s, (g x)^3 ≤ (rowDegree R i : ℝ)^3 := by
    have hh := common_cube_sum_le R hf i
    rw [Finset.filter_ne'] at hh
    dsimp [g,s,common,rowDegree]
    exact_mod_cast hh
  have hg := cube_sum_bound s g (rowDegree R i) t (by intros; positivity) (by positivity) ht0 hcard hcube
  have hsum : (∑ x ∈ s, (common R i x : ℝ)) ≤ ∑ x ∈ s, (g x+2) := by
    apply Finset.sum_le_sum
    intro x hx
    have hh : common R i x ≤ (common R i x - 2) + 2 := by omega
    dsimp [g]
    exact_mod_cast hh
  have hs := Finset.sum_erase_add (s := (Finset.univ : Finset α)) (fun x => (common R i x : ℝ)) (Finset.mem_univ i)
  change (∑ x ∈ s, (common R i x : ℝ)) + _ = _ at hs
  rw [common_self] at hs
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  have hc : (s.card : ℝ) ≤ (Fintype.card α : ℝ) := by rwa [ht] at hcard
  nlinarith only [hg,hsum,hs,hc]

theorem furedi_bound {α β : Type*} [Fintype α] [Fintype β]
    (R : α → β → Prop) [DecidableRel R] (hf : Free 3 R)
    (t : ℝ) (ht0 : 0 ≤ t) (ht : t^3 = (Fintype.card α : ℝ)) :
    ((∑ i, (Finset.univ.filter (R i)).card) : ℝ) ≤
      (Fintype.card β : ℝ)*t^2 + 2*t^4 + (Fintype.card β : ℝ) := by
  classical
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset α)) => row_common_bound R hf i t ht0 ht)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hsum
  have hmoment : (∑ i : α, ∑ x : α, (common R i x : ℝ)) = ∑ j : β, (colDegree R j : ℝ)^2 := by
    exact_mod_cast sum_common_eq_sum_colDegree_sq R
  rw [hmoment] at hsum
  have hedge : (∑ j : β, (colDegree R j : ℝ)) = (edges R : ℝ) := by
    exact_mod_cast (edges_eq_sum_colDegree R).symm
  have hrow : (∑ i : α, (rowDegree R i : ℝ)) = (edges R : ℝ) := by simp [edges]
  rw [hrow] at hsum
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset β)
    (fun j => (colDegree R j : ℝ)) (fun _ => (1 : ℝ))
  simp only [mul_one,one_pow,Finset.sum_const,nsmul_eq_mul, Finset.card_univ] at hcs
  rw [hedge] at hcs
  have hquad : (edges R : ℝ)^2 ≤ (1+t^2)*(Fintype.card β : ℝ)*(edges R : ℝ) + 2*(Fintype.card β : ℝ)*(Fintype.card α : ℝ)^2 := by
    have hh := mul_le_mul_of_nonneg_right hsum (show (0 : ℝ) ≤ Fintype.card β by positivity)
    nlinarith only [hcs,hh]
  simpa [edges,rowDegree] using quadratic_bound (edges R) (Fintype.card α) (Fintype.card β) t
    (by positivity) (by positivity) ht0 ht.symm hquad

end Separation
