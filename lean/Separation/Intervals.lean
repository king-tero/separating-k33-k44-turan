import Separation.Bounds

set_option autoImplicit false
namespace Separation

lemma interval_polynomial (M n : ℝ) (hM : 0 < M)
    (hlo : 9 * M ≤ 8 * n) (hhi : 8 * n ≤ 11 * M) :
    8 * (0.51 : ℝ)^3 * n^5 < (2*n-M)^3 * M^2 := by
  let a := 11*M-8*n
  let b := 8*n-9*M
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hab : 0 < a ∨ 0 < b := by
    by_contra h
    push Not at h
    dsimp [a, b] at h
    linarith
  have hid : 131072000000 * ((2*n-M)^3 * M^2 - 8 * (0.51 : ℝ)^3 * n^5) =
      167091101*a^5 + 1732223395*a^4*b + 5229879410*a^3*b^2 +
      6619630390*a^2*b^3 + 3547551905*a*b^4 + 588423799*b^5 := by
    dsimp [a, b]
    ring
  have hp : 0 < 167091101*a^5 + 1732223395*a^4*b + 5229879410*a^3*b^2 +
      6619630390*a^2*b^3 + 3547551905*a*b^4 + 588423799*b^5 := by
    rcases hab with ha' | hb' <;> positivity
  nlinarith only [hid, hp]

theorem interval_gain (q : ℕ) (hq : ∃ m : ℕ, 0 < m ∧ q = 2^m) (n : ℕ)
    (hlo : 9*size q ≤ 8*n) (hhi : 8*n ≤ 11*size q) :
    (0.51 : ℝ)*(n : ℝ)^(5/3 : ℝ) < (E4 n : ℝ) := by
  have hq2 : 2 ≤ q := by
    obtain ⟨m, hm, rfl⟩ := hq
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hp : 1 ≤ 2^k := Nat.one_le_pow k 2 (by decide)
    rw [pow_succ]
    omega
  have hq1 : 1 ≤ q := by omega
  have hMpos : 0 < size q := by
    dsimp [size]
    exact Nat.mul_pos (by omega) (by positivity)
  have hMn : size q ≤ n := by omega
  have hr : n-size q ≤ size q := by omega
  have hind := independent_bound q hq (n-size q) hr
  rw [Nat.add_sub_of_le hMn] at hind
  have he : (2*(n:ℝ)-(size q:ℝ))*(q:ℝ)^2 ≤ 2*(E4 n:ℝ) := by
    have hc : ((size q:ℝ)+2*((n-size q:ℕ):ℝ))*(q:ℝ)^2 ≤ 2*(E4 n:ℝ) := by
      exact_mod_cast hind
    rw [Nat.cast_sub hMn] at hc
    nlinarith only [hc]
  have hsize : (size q:ℝ) ≤ (q:ℝ)^3 := by
    have hqr : (2:ℝ) ≤ q := by exact_mod_cast hq2
    have hqs : (q:ℝ) ≤ (q:ℝ)^2 := by nlinarith
    simp only [size, Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_one, Nat.cast_add,
      Nat.cast_pow]
    nlinarith
  have hsq : (size q:ℝ)^2 ≤ (q:ℝ)^6 := by
    have h := mul_self_le_mul_self (Nat.cast_nonneg (size q)) hsize
    nlinarith only [h]
  have hMr : (0:ℝ) < size q := by exact_mod_cast hMpos
  have hlr : 9*(size q:ℝ) ≤ 8*(n:ℝ) := by exact_mod_cast hlo
  have hhr : 8*(n:ℝ) ≤ 11*(size q:ℝ) := by exact_mod_cast hhi
  have hp := interval_polynomial (size q:ℝ) (n:ℝ) hMr hlr hhr
  have hbase : 0 ≤ 2*(n:ℝ)-(size q:ℝ) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsq (pow_nonneg hbase 3)
  have hecube : ((2*(n:ℝ)-(size q:ℝ))*(q:ℝ)^2)^3 ≤ (2*(E4 n:ℝ))^3 := by
    gcongr
  have hn : ((n:ℝ)^(5/3:ℝ))^3 = (n:ℝ)^5 := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    norm_num
  apply (Odd.pow_lt_pow (by decide : Odd 3)).mp
  rw [mul_pow, hn]
  nlinarith only [hp, hmul, hecube]

end Separation
