import Separation.Furedi
import Separation.Ratio
import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option autoImplicit false
namespace Separation
open Finset

noncomputable def E3 (n : ℕ) : ℕ := SimpleGraph.extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3))

lemma graph_relation_free {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h : (completeBipartiteGraph (Fin 3) (Fin 3)).Free G) : Free 3 G.Adj := by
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

lemma upper_bound_of_matrix
    (hm : ∀ (n : ℕ) (R : Fin n → Fin n → Prop) [DecidableRel R], Free 3 R →
      ∀ t : ℝ, 0 ≤ t → t^3 = (n:ℝ) →
      ((∑ i, (univ.filter (R i)).card):ℝ) ≤ (n:ℝ)*t^2+2*t^4+(n:ℝ))
    (n : ℕ) : 2*(E3 n:ℝ) ≤ (n:ℝ)^(5/3:ℝ)+2*(n:ℝ)^(4/3:ℝ)+(n:ℝ) := by
  classical
  let t : ℝ := (n:ℝ)^(1/3:ℝ)
  have ht0 : 0 ≤ t := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have ht3 : t^3 = (n:ℝ) := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    norm_num
  have hb : (E3 n:ℝ) ≤ ((n:ℝ)^(5/3:ℝ)+2*(n:ℝ)^(4/3:ℝ)+(n:ℝ))/2 := by
    change (SimpleGraph.extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)):ℝ) ≤ _
    rw [← Fintype.card_fin n]
    apply (SimpleGraph.extremalNumber_le_iff_of_nonneg _ (by positivity)).mpr
    intro G _ hG
    have h := hm n G.Adj (graph_relation_free G hG) t ht0 ht3
    have he : (∑ i, (univ.filter (G.Adj i)).card) = 2*G.edgeFinset.card := by
      simpa only [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter] using G.sum_degrees_eq_twice_card_edges
    rw [← Nat.cast_sum, he, Nat.cast_mul, Nat.cast_ofNat] at h
    have hbound := cube_root_upper_bound n (2*(G.edgeFinset.card:ℝ)) t ht0 ht3 h
    simp only [Fintype.card_fin] at *
    linarith
  linarith
theorem upper_bound (n : ℕ) :
    2*(E3 n:ℝ) ≤ (n:ℝ)^(5/3:ℝ)+2*(n:ℝ)^(4/3:ℝ)+(n:ℝ) := by
  apply upper_bound_of_matrix
  intro m R _ hf t ht0 ht
  simpa only [Fintype.card_fin] using furedi_bound R hf t ht0 (by simpa using ht)
end Separation
