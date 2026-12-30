import Separation.Bounds
import Separation.Zarankiewicz

set_option autoImplicit false
namespace Separation
open Finset

lemma graph_relation_free_four {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h : (completeBipartiteGraph (Fin 4) (Fin 4)).Free G) : Free 4 G.Adj := by
  classical
  intro x y hx hy ha
  apply h
  apply SimpleGraph.completeBipartiteGraph_isContained_iff.mpr
  refine ⟨univ.image x, univ.image y, ?_, ?_, ?_⟩
  · simp [Finset.card_image_of_injective, hx]
  · simp [Finset.card_image_of_injective, hy]
  · intro a ha' b hb'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb'
    exact ha i j

theorem Z4_rect (q : ℕ) (hq : ∃ m : ℕ, 0 < m ∧ q = 2^m)
    (a : ℕ) (ha : a ≤ size q) : 2*a*q^2 ≤ Z 4 a (2*size q) := by
  classical
  obtain ⟨C,π,hs,_,hC,_,h4⟩ := two_systems q hq
  let e : Fin a → Fin (size q) := Fin.castLE ha
  let R := fun (i : Fin a) (j : Fin (size q) ⊕ Fin (size q)) =>
    joinR C (fun x y => C (π x) y) (e i) j
  have hf : Free 4 R := by
    intro x y hx hy h
    exact h4 (e ∘ x) y ((Fin.castLE_injective ha).comp hx) hy h
  have hd : ∀ i : Fin a, rowDegree R i = 2*q^2 := by
    intro i
    have hrow (x : Fin (size q)) : (univ.filter (C x)).card = q^2 := by
      have he : {y // C x y} ≃ {y // C y x} :=
        Equiv.subtypeEquivRight (fun y => ⟨fun h => hs h, fun h => hs h⟩)
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr he]
      exact hC x
    rw [rowDegree, Finset.card_filter, Fintype.sum_sum_type]
    change (∑ j, if C (e i) j then 1 else 0) +
      (∑ j, if C (π (e i)) j then 1 else 0) = 2*q^2
    rw [← Finset.card_filter, ← Finset.card_filter, hrow, hrow, two_mul]
  have he : edges R = 2*a*q^2 := by
    simp only [edges, hd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have h := le_Z R hf
  simpa only [he, Fintype.card_fin, Fintype.card_sum, two_mul] using h

theorem double_cover (n : ℕ) : 2 * E4 n ≤ Z 4 n n := by
  classical
  have h : E4 n ≤ Z 4 n n / 2 := by
    change SimpleGraph.extremalNumber n (completeBipartiteGraph (Fin 4) (Fin 4)) ≤ _
    rw [← Fintype.card_fin n, SimpleGraph.extremalNumber_le_iff]
    intro G _ hG
    have hh := le_Z G.Adj (graph_relation_free_four G hG)
    have he : edges G.Adj = 2*G.edgeFinset.card := by
      simpa only [edges, rowDegree, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
        using G.sum_degrees_eq_twice_card_edges
    simp only [he, Fintype.card_fin] at hh ⊢
    omega
  omega

theorem rectangular_subsequence :
    ∃ n : ℕ → ℕ, Filter.Tendsto n Filter.atTop Filter.atTop ∧
      ∀ i, 2*gamma*(n i : ℝ)^(5/3 : ℝ) ≤ (Z 4 (n i) (n i) : ℝ) := by
  obtain ⟨n,hn,h⟩ := separation_subsequence
  refine ⟨n,hn,fun i => ?_⟩
  have hd : (2:ℝ)*(E4 (n i):ℝ) ≤ (Z 4 (n i) (n i):ℝ) := by
    exact_mod_cast double_cover (n i)
  linarith [h i]
end Separation
