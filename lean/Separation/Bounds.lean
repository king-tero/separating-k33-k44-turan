import Separation.Matrix
import Separation.Matching
import Separation.Upper

set_option autoImplicit false
namespace Separation

noncomputable def E4 (n : ℕ) : ℕ :=
  SimpleGraph.extremalNumber n (completeBipartiteGraph (Fin 4) (Fin 4))

noncomputable def gamma : ℝ := (432 / 3125 : ℝ) ^ (1 / 3 : ℝ)

/-- Every admissible number of additional vertices, including a matching among them. -/
theorem finite_bound (q : ℕ) (hq : ∃ m : ℕ, 0 < m ∧ q = 2^m) (r : ℕ) (hr : r ≤ size q) :
    (size q + 2*r)*q^2 + 2*(r/2) ≤ 2 * E4 (size q + r) := by
  obtain ⟨C,π,hs,hl,hC,h3,h4⟩ := two_systems q hq
  have h := matching_extremal_bound C (fun x y => C (π x) y) hs hl (q^2) r hC
    (permuted_degree C hC π) h3 h4 (by simpa using hr)
  simpa only [Fintype.card_fin, E4] using h

theorem independent_bound (q : ℕ) (hq : ∃ m : ℕ, 0 < m ∧ q = 2^m) (r : ℕ) (hr : r ≤ size q) :
    (size q + 2*r)*q^2 ≤ 2 * E4 (size q + r) :=
  (Nat.le_add_right _ _).trans (finite_bound q hq r hr)

/-- A sequence tending to infinity with a uniform coefficient in the ordinary Turán bound. -/
theorem separation_subsequence :
    ∃ n : ℕ → ℕ, Filter.Tendsto n Filter.atTop Filter.atTop ∧
      ∀ i, gamma * (n i : ℝ)^(5/3 : ℝ) ≤ (E4 (n i) : ℝ) :=
  finite_bound_subsequence E4 independent_bound

/-- Arbitrarily large orders with a strictly larger edge ratio than any prescribed c < 2γ. -/
theorem separation_ratio (c : ℝ) (hc : 0 ≤ c) (hgap : c < 2 * gamma) :
    ∀ L : ℕ, ∃ n : ℕ, L ≤ n ∧ c * (E3 n : ℝ) < (E4 n : ℝ) :=
  cofinal_ratio_comparison E3 E4 c gamma hc (by linarith) upper_bound
    (finite_bound_cofinal E4 independent_bound)

theorem separation_1034 :
    ∀ L : ℕ, ∃ n : ℕ, L ≤ n ∧ (1.034 : ℝ) * (E3 n : ℝ) < (E4 n : ℝ) :=
  cofinal_ratio_comparison E3 E4 _ gamma (by norm_num : (0 : ℝ) ≤ 1.034)
    separation_coefficient_gap upper_bound (finite_bound_cofinal E4 independent_bound)

end Separation
