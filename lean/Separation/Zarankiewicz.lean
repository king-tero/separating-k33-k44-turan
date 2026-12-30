import Separation.Furedi
import Mathlib.Order.Lattice.Nat
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
namespace Separation
open scoped BigOperators

noncomputable def edgeCount {α β : Type*} [Fintype α] [Fintype β] (R : α → β → Prop) : ℕ := by
  classical
  exact edges R

private lemma edgeCount_eq {α β : Type*} [Fintype α] [Fintype β] (R : α → β → Prop)
    [DecidableRel R] : edgeCount R = edges R := by
  classical
  simp only [edgeCount,edges,rowDegree,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : R i j <;> simp [h]

noncomputable def Z (j a b : ℕ) : ℕ := by
  classical
  exact sSup {d | ∃ R : Fin a → Fin b → Prop, Free j R ∧ edgeCount R = d}

private lemma edges_le_product {α β : Type*} [Fintype α] [Fintype β]
    (R : α → β → Prop) [DecidableRel R] : edges R ≤ Fintype.card α * Fintype.card β := by
  unfold edges
  calc
    _ ≤ ∑ _ : α, Fintype.card β := Finset.sum_le_sum (fun i _ => Finset.card_filter_le _ _)
    _ = _ := by simp

private lemma Z_bdd (j a b : ℕ) : BddAbove {d | ∃ R : Fin a → Fin b → Prop, Free j R ∧ edgeCount R = d} := by
  classical
  refine ⟨a*b, ?_⟩
  rintro d ⟨R,_,rfl⟩
  simpa only [edgeCount_eq, Fintype.card_fin] using edges_le_product R

private lemma edges_transport {α β α' β' : Type*} [Fintype α] [Fintype β]
    [Fintype α'] [Fintype β'] (R : α → β → Prop) [DecidableRel R]
    (e : α' ≃ α) (f : β' ≃ β) : edges (fun i j => R (e i) (f j)) = edges R := by
  classical
  simp only [edges,rowDegree,Finset.card_filter]
  apply Fintype.sum_equiv e
  intro i
  exact Fintype.sum_equiv f _ _ (fun _ => rfl)

theorem le_Z {α β : Type*} [Fintype α] [Fintype β]
    (R : α → β → Prop) [DecidableRel R] {j : ℕ} (hf : Free j R) :
    edges R ≤ Z j (Fintype.card α) (Fintype.card β) := by
  classical
  let e := (Fintype.equivFin α).symm
  let f := (Fintype.equivFin β).symm
  let S := fun i j => R (e i) (f j)
  have hs : Free j S := by
    intro x y hx hy hxy
    exact hf (e ∘ x) (f ∘ y) (e.injective.comp hx) (f.injective.comp hy) hxy
  have he : edges S = edges R := edges_transport R e f
  exact le_csSup (Z_bdd _ _ _) ⟨S,hs,(edgeCount_eq S).trans he⟩

private lemma Z3_attained (a b : ℕ) : ∃ R : Fin a → Fin b → Prop, Free 3 R ∧ edgeCount R = Z 3 a b := by
  classical
  apply Nat.sSup_mem _ (Z_bdd 3 a b)
  refine ⟨0, (fun _ _ => False), ?_, ?_⟩
  · intro x y hx hy hxy
    exact hxy 0 0
  · simp [edgeCount,edges,rowDegree]

theorem Z3_upper (a b : ℕ) :
    (Z 3 a b : ℝ) ≤ (a:ℝ)*(b:ℝ)^(2/3:ℝ)+2*(b:ℝ)^(4/3:ℝ)+(a:ℝ) := by
  classical
  obtain ⟨R,hf,he⟩ := Z3_attained a b
  let S := fun j i => R i j
  have hs : Free 3 S := by
    intro x y hx hy hxy
    exact hf y x hy hx (fun i j => hxy j i)
  let t : ℝ := (b:ℝ)^(1/3:ℝ)
  have ht0 : 0 ≤ t := Real.rpow_nonneg (Nat.cast_nonneg b) _
  have ht3 : t^3 = (b:ℝ) := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg b)]
    norm_num
  have h := furedi_bound S hs t ht0 (by simpa using ht3)
  have hed : edges S = edges R := by
    simpa [edges,rowDegree,S,colDegree] using (edges_eq_sum_colDegree R).symm
  rw [← Nat.cast_sum] at h
  change (edges S : ℝ) ≤ _ at h
  rw [hed,← edgeCount_eq R,he] at h
  have ht2 : t^2 = (b:ℝ)^(2/3:ℝ) := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg b)]
    norm_num
  have ht4 : t^4 = (b:ℝ)^(4/3:ℝ) := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg b)]
    norm_num
  simpa only [Fintype.card_fin,ht2,ht4] using h

end Separation
