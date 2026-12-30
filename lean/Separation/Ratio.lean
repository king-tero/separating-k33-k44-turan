import Separation.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false
namespace Separation
open Filter

lemma eventual_ratio_comparison (E3 E4 : ℕ → ℕ) (c γ : ℝ)
    (hc : 0 ≤ c) (hgap : c / 2 < γ)
    (hu : ∀ n : ℕ, 2*(E3 n:ℝ) ≤ (n:ℝ)^(5/3:ℝ) +
      2*(n:ℝ)^(4/3:ℝ) + (n:ℝ)) :
    ∀ᶠ n : ℕ in atTop, γ*(n:ℝ)^(5/3:ℝ) ≤ (E4 n:ℝ) →
      c*(E3 n:ℝ) < (E4 n:ℝ) := by
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/3)).comp hnat
  have h2 := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2/3)).comp hnat
  have hl : Tendsto (fun n : ℕ => c/2*(1+2*(n:ℝ)^(-(1/3:ℝ))+
      (n:ℝ)^(-(2/3:ℝ)))) atTop (nhds (c/2)) := by
    have h := (tendsto_const_nhds (x := c/2)).mul
      (((tendsto_const_nhds (x := (1:ℝ))).add
        ((tendsto_const_nhds (x := (2:ℝ))).mul h1)).add h2)
    simpa only [mul_zero, add_zero, mul_one, Function.comp_apply] using h
  have he := hl.eventually (gt_mem_nhds hgap)
  filter_upwards [he, eventually_ge_atTop 1] with n hn hn1
  intro hlow
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
  have ha : (n:ℝ)^(5/3:ℝ) * (n:ℝ)^(-(1/3:ℝ)) = (n:ℝ)^(4/3:ℝ) := by
    rw [← Real.rpow_add hn0]; norm_num
  have hb : (n:ℝ)^(5/3:ℝ) * (n:ℝ)^(-(2/3:ℝ)) = (n:ℝ) := by
    rw [← Real.rpow_add hn0]; norm_num
  have hm := mul_le_mul_of_nonneg_left (hu n) (show 0 ≤ c/2 by positivity)
  have ht := mul_lt_mul_of_pos_right hn (Real.rpow_pos_of_pos hn0 (5/3:ℝ))
  nlinarith

theorem cofinal_ratio_comparison (E3 E4 : ℕ → ℕ) (c γ : ℝ)
    (hc : 0 ≤ c) (hgap : c / 2 < γ)
    (hu : ∀ n : ℕ, 2*(E3 n:ℝ) ≤ (n:ℝ)^(5/3:ℝ) +
      2*(n:ℝ)^(4/3:ℝ) + (n:ℝ))
    (hl : ∀ L : ℕ, ∃ n : ℕ, L ≤ n ∧ γ*(n:ℝ)^(5/3:ℝ) ≤ (E4 n:ℝ)) :
    ∀ L : ℕ, ∃ n : ℕ, L ≤ n ∧ c*(E3 n:ℝ) < (E4 n:ℝ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventual_ratio_comparison E3 E4 c γ hc hgap hu)
  intro L
  obtain ⟨n, hn, hb⟩ := hl (max L N)
  exact ⟨n, le_trans (le_max_left _ _) hn, hN n (le_trans (le_max_right _ _) hn) hb⟩

lemma cube_root_upper_bound (n : ℕ) (e t : ℝ) (ht : 0 ≤ t)
    (htn : t^3 = (n:ℝ)) (he : e ≤ (n:ℝ)*t^2 + 2*t^4 + (n:ℝ)) :
    e ≤ (n:ℝ)^(5/3:ℝ) + 2*(n:ℝ)^(4/3:ℝ) + (n:ℝ) := by
  have h4 : (n:ℝ)^(4/3:ℝ) = t^4 := by
    rw [← htn, ← Real.rpow_natCast_mul ht]
    norm_num
  have h5 : (n:ℝ)^(5/3:ℝ) = t^5 := by
    rw [← htn, ← Real.rpow_natCast_mul ht]
    norm_num
  rw [h4, h5]
  rw [← htn] at he
  nlinarith

lemma separation_coefficient_gap : (1.034:ℝ)/2 < (432/3125:ℝ)^(1/3:ℝ) := by
  have hc : ((432/3125:ℝ)^(1/3:ℝ))^3 = 432/3125 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 432/3125)]
    norm_num
  apply (Odd.pow_lt_pow (by decide : Odd 3)).mp
  rw [hc]
  norm_num

end Separation
