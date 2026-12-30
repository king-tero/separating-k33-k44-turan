import Separation.Ratio
import Separation.Matrix
import Separation.Rectangles

set_option autoImplicit false
namespace Separation
open Filter

lemma rectangular_coefficient_gap (c : ℝ) (hc : c < (2:ℝ)^(1/3:ℝ)) :
    c*(2:ℝ)^(2/3:ℝ) < 2 := by
  have h := mul_lt_mul_of_pos_right hc (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (2/3:ℝ))
  have he : (2:ℝ)^(1/3:ℝ)*(2:ℝ)^(2/3:ℝ)=2 := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]; norm_num
  rwa [he] at h

lemma eventual_rectangular_comparison (A B : ℕ → ℕ) (c : ℝ)
    (hc : 0 ≤ c) (hgap : c < (2:ℝ)^(1/3:ℝ))
    (hu : ∀ n : ℕ, (A n:ℝ) ≤ (n:ℝ)*(2*(n:ℝ))^(2/3:ℝ) +
      2*(2*(n:ℝ))^(4/3:ℝ) + (n:ℝ)) :
    ∀ᶠ n : ℕ in atTop, 2*(n:ℝ)^(5/3:ℝ) ≤ (B n:ℝ) →
      c*(A n:ℝ) < (B n:ℝ) := by
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/3)).comp hnat
  have h2 := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2/3)).comp hnat
  have hl : Tendsto (fun n : ℕ => c*((2:ℝ)^(2/3:ℝ) +
      (2*(2:ℝ)^(4/3:ℝ))*(n:ℝ)^(-(1/3:ℝ)) + (n:ℝ)^(-(2/3:ℝ))))
      atTop (nhds (c*(2:ℝ)^(2/3:ℝ))) := by
    have h := (tendsto_const_nhds (x := c)).mul
      (((tendsto_const_nhds (x := (2:ℝ)^(2/3:ℝ))).add
        ((tendsto_const_nhds (x := 2*(2:ℝ)^(4/3:ℝ))).mul h1)).add h2)
    simpa only [mul_zero, add_zero, Function.comp_apply] using h
  have he := hl.eventually (gt_mem_nhds (rectangular_coefficient_gap c hgap))
  filter_upwards [he, eventually_ge_atTop 1] with n hn hn1
  intro hlow
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn1
  have ha : (n:ℝ)^(5/3:ℝ)*(n:ℝ)^(-(1/3:ℝ))=(n:ℝ)^(4/3:ℝ) := by
    rw [← Real.rpow_add hn0]; norm_num
  have hb : (n:ℝ)^(5/3:ℝ)*(n:ℝ)^(-(2/3:ℝ))=(n:ℝ) := by
    rw [← Real.rpow_add hn0]; norm_num
  have hd : (n:ℝ)*(n:ℝ)^(2/3:ℝ)=(n:ℝ)^(5/3:ℝ) := by
    nth_rw 1 [← Real.rpow_one (n:ℝ)]
    rw [← Real.rpow_add hn0]; norm_num
  have hm := mul_le_mul_of_nonneg_left (hu n) hc
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hn0.le,
    Real.mul_rpow (by norm_num : (0:ℝ)≤2) hn0.le] at hm
  have ht := mul_lt_mul_of_pos_right hn (Real.rpow_pos_of_pos hn0 (5/3:ℝ))
  have hid : c * ((n:ℝ) * ((2:ℝ)^(2/3:ℝ)*(n:ℝ)^(2/3:ℝ)) +
      2*((2:ℝ)^(4/3:ℝ)*(n:ℝ)^(4/3:ℝ)) + (n:ℝ)) =
      c*((2:ℝ)^(2/3:ℝ) + 2*(2:ℝ)^(4/3:ℝ)*(n:ℝ)^(-(1/3:ℝ)) +
      (n:ℝ)^(-(2/3:ℝ)))*(n:ℝ)^(5/3:ℝ) := by
    linear_combination c*(2:ℝ)^(2/3:ℝ)*hd - c*(2*(2:ℝ)^(4/3:ℝ))*ha - c*hb
  rw [← hid] at ht
  linarith

lemma size_tendsto : Tendsto size atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (b+2)] with q hq
  dsimp [size]
  have h : 1 ≤ q^2+1 := by omega
  have hm := Nat.mul_le_mul_left (q-1) h
  omega

lemma size_le_cube (q : ℕ) : size q ≤ q^3 := by
  by_cases hq : q=0
  · subst q; norm_num [size]
  have hsub := Nat.sub_add_cancel (show 1 ≤ q by omega)
  dsimp [size]
  nlinarith [sq_nonneg (q:ℤ)]

lemma rectangle_lower_bound (q : ℕ) (e : ℝ)
    (he : (2*size q*q^2:ℕ) ≤ e) :
    2*(size q:ℝ)^(5/3:ℝ) ≤ e := by
  have hM : (size q:ℝ) ≤ (q:ℝ)^3 := by exact_mod_cast size_le_cube q
  have hp := Real.rpow_le_rpow (by positivity : (0:ℝ)≤size q) hM (by norm_num : (0:ℝ)≤2/3)
  rw [← Real.rpow_natCast_mul (by positivity : (0:ℝ)≤q)] at hp
  norm_num at hp
  have hm := mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ)≤2*size q)
  have hid : (size q:ℝ)*(size q:ℝ)^(2/3:ℝ)=(size q:ℝ)^(5/3:ℝ) := by
    by_cases hz : size q=0
    · simp [hz, Real.zero_rpow (by norm_num : (5/3:ℝ)≠0)]
    have hp : (0:ℝ)<size q := by exact_mod_cast Nat.pos_of_ne_zero hz
    nth_rw 1 [← Real.rpow_one (size q:ℝ)]
    rw [← Real.rpow_add hp]; norm_num
  push_cast at he
  nlinarith

/-- Rectangular separation at every sufficiently large admissible field order. -/
theorem rectangular_comparison_eventually (c : ℝ) (hc : c < (2:ℝ)^(1/3:ℝ)) :
    ∀ᶠ q : ℕ in atTop, (∃ m : ℕ, 0 < m ∧ q=2^m) →
      c*(Z 3 (size q) (2*size q):ℝ) < (Z 4 (size q) (2*size q):ℝ) := by
  have hroot : (0:ℝ)<(2:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hgap : max c 0 < (2:ℝ)^(1/3:ℝ) := max_lt hc hroot
  have hu : ∀ n : ℕ, (Z 3 n (2*n):ℝ) ≤ (n:ℝ)*(2*(n:ℝ))^(2/3:ℝ) +
      2*(2*(n:ℝ))^(4/3:ℝ) + (n:ℝ) := by
    intro n
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using Z3_upper n (2*n)
  have he := size_tendsto.eventually
    (eventual_rectangular_comparison (fun n => Z 3 n (2*n)) (fun n => Z 4 n (2*n))
      (max c 0) (le_max_right _ _) hgap hu)
  filter_upwards [he] with q hq
  intro hp
  have hl := Z4_rect q hp (size q) le_rfl
  have hlR : ((2*size q*q^2:ℕ):ℝ) ≤ (Z 4 (size q) (2*size q):ℝ) := by
    exact_mod_cast hl
  have hstrict := hq (rectangle_lower_bound q _ hlR)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left c 0) (by positivity)) hstrict

/-- In particular every constant below the cube root of two works along all large powers of two. -/
theorem rectangular_comparison_powers (c : ℝ) (hc : c < (2:ℝ)^(1/3:ℝ)) :
    ∀ᶠ m : ℕ in atTop,
      c*(Z 3 (size (2^m)) (2*size (2^m)):ℝ) <
        (Z 4 (size (2^m)) (2*size (2^m)):ℝ) := by
  have hp : Tendsto (fun m : ℕ => 2^m) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b] with m hm
    exact hm.trans (Nat.le_of_lt Nat.lt_two_pow_self)
  have he := hp.eventually (rectangular_comparison_eventually c hc)
  filter_upwards [he, eventually_ge_atTop 1] with m hm hm1
  exact hm ⟨m, by omega, rfl⟩

end Separation
