import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

set_option autoImplicit false
namespace Separation

lemma asymptotic_real_bound (s q e : ℝ) (hs : 0 ≤ s) (_hq : 0 ≤ q)
    (he : 3 * s * q ^ 2 ≤ e) (hsize : 4 * s ≤ q ^ 3) :
    (432 / 3125 : ℝ) ^ (1 / 3 : ℝ) * (5 * s) ^ (5 / 3 : ℝ) ≤ e := by
  have he0 : 0 ≤ e := le_trans (by positivity) he
  have hc : ((432 / 3125 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 432 / 3125 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 432 / 3125)]
    norm_num
  have hn : ((5 * s) ^ (5 / 3 : ℝ)) ^ 3 = (5 * s) ^ 5 := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hsq : 16 * s ^ 2 ≤ q ^ 6 := by
    have := mul_self_le_mul_self (by positivity : (0:ℝ) ≤ 4*s) hsize
    nlinarith
  have hecube : (3 * s * q ^ 2) ^ 3 ≤ e ^ 3 := by gcongr
  have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0:ℝ) ≤ 27*s^3)
  have hcube : ((432 / 3125 : ℝ) ^ (1 / 3 : ℝ) * (5*s) ^ (5/3:ℝ)) ^ 3 ≤ e ^ 3 := by
    rw [mul_pow, hc, hn]
    nlinarith
  exact (Odd.pow_le_pow (by decide : Odd 3)).mp hcube

/-- The finite inequality already forces the optimal coefficient at cofinally many orders. -/
theorem finite_bound_cofinal (E : ℕ → ℕ)
    (h : ∀ q : ℕ, (∃ m : ℕ, 0 < m ∧ q = 2 ^ m) →
      ∀ r : ℕ, r ≤ (q-1)*(q^2+1) →
        ((q-1)*(q^2+1)+2*r)*q^2 ≤ 2*E ((q-1)*(q^2+1)+r)) :
    ∀ L : ℕ, ∃ n : ℕ, L ≤ n ∧
      (432/3125:ℝ)^(1/3:ℝ) * (n:ℝ)^(5/3:ℝ) ≤ (E n:ℝ) := by
  intro L
  let t := 2 ^ L
  let q := 4 * t
  let M := (q-1)*(q^2+1)
  let s := t * (q^2-q+1)
  have ht : 1 ≤ t := Nat.one_le_pow L 2 (by decide)
  have hq : 4 ≤ q := by dsimp [q]; omega
  have hq2 : q ≤ q^2 := by nlinarith
  have hsub := Nat.sub_add_cancel hq2
  have hsub1 := Nat.sub_add_cancel (show 1 ≤ q by omega)
  have hM : M + 1 = 4 * s := by
    dsimp [M, s]
    dsimp [q] at *
    nlinarith
  have hs : t ≤ s := by
    dsimp [s]
    nlinarith
  have hr : s+1 ≤ M := by omega
  have hn : M+(s+1) = 5*s := by omega
  have hp : ∃ m : ℕ, 0 < m ∧ q = 2^m := by
    refine ⟨L+2, by omega, ?_⟩
    dsimp [q, t]
    rw [pow_add]
    ring
  have hb := h q hp (s+1) hr
  rw [hn] at hb
  have hbound : 3*s*q^2 ≤ E (5*s) := by
    change (M + 2*(s+1))*q^2 ≤ 2*E (5*s) at hb
    have hm := congrArg (fun x : ℕ => x*q^2) hM
    nlinarith
  have hsize : 4*s ≤ q^3 := by
    dsimp [M] at hM
    nlinarith
  refine ⟨5*s, ?_, ?_⟩
  · have hpow := (Nat.lt_two_pow_self : L < 2^L)
    dsimp [t] at hs
    omega
  · have hbR : 3*(s:ℝ)*(q:ℝ)^2 ≤ (E (5*s):ℝ) := by exact_mod_cast hbound
    have hzR : 4*(s:ℝ) ≤ (q:ℝ)^3 := by exact_mod_cast hsize
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      asymptotic_real_bound (s:ℝ) (q:ℝ) (E (5*s):ℝ)
        (by positivity) (by positivity) hbR hzR

/-- A subsequence tending to infinity attains the coefficient without an error term. -/
theorem finite_bound_subsequence (E : ℕ → ℕ)
    (h : ∀ q : ℕ, (∃ m : ℕ, 0 < m ∧ q = 2 ^ m) →
      ∀ r : ℕ, r ≤ (q-1)*(q^2+1) →
        ((q-1)*(q^2+1)+2*r)*q^2 ≤ 2*E ((q-1)*(q^2+1)+r)) :
    ∃ n : ℕ → ℕ, Filter.Tendsto n Filter.atTop Filter.atTop ∧
      ∀ i, (432/3125:ℝ)^(1/3:ℝ) * (n i:ℝ)^(5/3:ℝ) ≤ (E (n i):ℝ) := by
  classical
  choose n hn hb using finite_bound_cofinal E h
  refine ⟨n, ?_, hb⟩
  apply Filter.tendsto_atTop.mpr
  intro b
  filter_upwards [Filter.eventually_ge_atTop b] with i hi
  exact hi.trans (hn i)

end Separation
