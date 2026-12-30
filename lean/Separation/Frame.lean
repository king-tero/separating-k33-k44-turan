import Separation.Elliptic
import Separation.Pencil

set_option autoImplicit false

namespace Separation

variable {k : Type*} [Field k] [CharP k 2] {δ : k}

theorem nonorthogonal (hg : Good δ) {x y : Cone δ} {a : V k}
    (hne : x ≠ y) (hx : B x.val a = 1) (hy : B y.val a = 1) :
    B x.val y.val ≠ 0 := by
  intro ho
  obtain ⟨t, ht⟩ := proportional hg x.property y.property ho
  rw [ht, B_smul_left, hx, mul_one] at hy
  exact hne (Subtype.ext (by simpa [hy] using ht.symm))

/-- Coordinates adapted to two trace columns, labelled A and A+D. -/
structure Frame (δ : k) (A D : V k) where
  u : k
  R : V k
  hAD : B A D = Q δ D
  nd : Q δ D ≠ 0
  hT : Q δ (u • D + J δ D) = 0
  hR : Q δ R = 0
  hTD : B (u • D + J δ D) D = 0
  hRD : B R D = 0
  hTR : B (u • D + J δ D) R = Q δ D
  hTA : B (u • D + J δ D) A ≠ 0

private lemma tangent [Finite k] (hg : Good δ) {a : Cone δ} {D : V k}
    (ha : B a.val D = Q δ D) (hd : Q δ D ≠ 0) :
    ∃ t : k, Null δ (t • D + J δ D) ∧ B (t • D + J δ D) D = 0 ∧
      B (t • D + J δ D) a.val ≠ 0 := by
  obtain ⟨t, ht⟩ := isSquare_of_charTwo' (Q δ (J δ D) / Q δ D)
  have hu : Q δ (J δ D) = t^2 * Q δ D := by
    rw [pow_two]
    exact (div_eq_iff hd).mp ht
  let T := t • D + J δ D
  have hJD : B (J δ D) D = 0 := by
    rw [B_J_left, B_self, add_zero]
    unfold H
    ring_nf
    simp [CharTwo.two_eq_zero]
  have hTD : B T D = 0 := by simp [T, B_add_left, B_smul_left, hJD]
  have hT : Null δ T := by
    constructor
    · intro hz
      have hh := N_jmul δ t 1 D a.val
      unfold T at hz
      rw [one_smul, hz] at hh
      have h0 : N δ 0 a.val = 0 := by simp [N, H, B, nm]
      rw [h0, eq_comm] at hh
      rcases mul_eq_zero.mp hh with h | h
      · exact one_ne_zero (hg _ _ h).2
      · have := (hg _ _ h).2
        rw [B_symm, ha] at this
        exact hd this
    · dsimp only [T]
      rw [Q_add, Q_smul, B_smul_left, B_symm D, hJD, hu]
      simp [CharTwo.add_self_eq_zero]
  refine ⟨t, hT, hTD, ?_⟩
  intro h
  obtain ⟨c, hc⟩ := proportional hg hT a.property h
  rw [hc, B_smul_left, hTD, mul_zero] at ha
  exact hd ha.symm

theorem two_columns [Finite k] (hg : Good δ) {a b x y : Cone δ}
    (hab : a ≠ b) (hxy : x ≠ y) (hxa : traceTest δ x a) (hxb : traceTest δ x b)
    (hya : traceTest δ y a) (hyb : traceTest δ y b) :
    Nonempty (Frame δ a.val (a.val+b.val)) := by
  let D := a.val+b.val
  unfold traceTest at hxa hxb hya hyb
  have hd : Q δ D ≠ 0 := by
    simpa [D, Q_add, a.property.2, b.property.2] using
      nonorthogonal hg (a := x.val) hab ((B_symm _ _).trans hxa) ((B_symm _ _).trans hxb)
  have ha : B a.val D = Q δ D := by
    simp [D, B_add_right, Q_add, a.property.2, b.property.2]
  obtain ⟨u, ht, htd, hta⟩ := tangent hg ha hd
  let T := u • D + J δ D
  have hr : ∃ z : Cone δ, B z.val D = 0 ∧ B T z.val ≠ 0 := by
    by_cases hx : B T x.val = 0
    · refine ⟨y, by simp [D, B_add_right, hya, hyb, CharTwo.add_self_eq_zero], ?_⟩
      obtain ⟨c,hc⟩ := proportional hg ht x.property hx
      have hn := nonorthogonal hg hxy hxa hya
      change x.val = c • T at hc
      rw [hc, B_smul_left] at hn
      exact right_ne_zero_of_mul hn
    · exact ⟨x, by simp [D, B_add_right, hxa, hxb, CharTwo.add_self_eq_zero], hx⟩
  obtain ⟨z, hz, hn⟩ := hr
  refine ⟨⟨u, (Q δ D / B T z.val) • z.val, ha, hd, ht.2, ?_, htd, ?_, ?_, hta⟩⟩
  · simp [Q_smul, z.property.2]
  · dsimp only [D] at hz
    rw [B_smul_left, hz, mul_zero]
  · exact (B_smul_right _ _ _).trans (div_mul_cancel₀ _ hn)

namespace Frame
variable {A D : V k} (f : Frame δ A D)

def T : V k := f.u • D + J δ D

section
omit [CharP k 2]
lemma td : B f.T D = 0 := f.hTD
lemma tr : B f.T f.R = Q δ D := f.hTR
lemma ta : B f.T A ≠ 0 := f.hTA
lemma qt : Q δ f.T = 0 := f.hT
lemma dt : B D f.T = 0 := by rw [B_symm, f.td]
lemma dr : B D f.R = 0 := by rw [B_symm, f.hRD]
lemma rt : B f.R f.T = Q δ D := by rw [B_symm, f.tr]
include f in
lemma da : B D A = Q δ D := by rw [B_symm, f.hAD]

end

def vec (a b c : k) : V k := a • f.T + b • D + c • f.R

private def full (x : V k) : V k := f.vec x.1.1 x.1.2 x.2.1 + x.2.2 • A

private lemma full_injective : Function.Injective f.full := by
  intro x y he
  have h4 := congrArg (fun z => B z D) he
  simp only [full, vec, B_add_left, B_smul_left, f.td, B_self, f.hRD,
    f.hAD, mul_zero, add_zero, zero_add] at h4
  have e4 := mul_right_cancel₀ f.nd h4
  have h3 := congrArg (fun z => B z f.T) he
  simp only [full, vec, B_add_left, B_smul_left, B_self, f.dt, f.rt,
    mul_zero, add_zero, zero_add, e4] at h3
  have e3 := mul_right_cancel₀ f.nd (add_right_cancel h3)
  have h1 := congrArg (fun z => B z f.R) he
  simp only [full, vec, B_add_left, B_smul_left, B_self, f.dr, f.tr,
    mul_zero, add_zero, e4] at h1
  have e1 := mul_right_cancel₀ f.nd (add_right_cancel h1)
  have h2 := congrArg (fun z => B z A) he
  simp only [full, vec, B_add_left, B_smul_left, B_self, f.da,
    mul_zero, add_zero, e1, e3] at h2
  have e2 := mul_right_cancel₀ f.nd (add_left_cancel (add_right_cancel h2))
  exact Prod.ext (Prod.ext e1 e2) (Prod.ext e3 e4)

include f in
lemma in_plane [Finite k] {z : V k} (hz : B z D = 0) : ∃ a b c, z = f.vec a b c := by
  obtain ⟨x,rfl⟩ := Finite.injective_iff_surjective.mp f.full_injective z
  simp only [full, vec, B_add_left, B_smul_left, f.td, B_self, f.hRD, f.hAD,
    mul_zero, add_zero, zero_add] at hz
  have h4 := (mul_eq_zero.mp hz).resolve_right f.nd
  exact ⟨x.1.1, x.1.2, x.2.1, by simp [full, h4]⟩

lemma qvec (a b c : k) : Q δ (f.vec a b c) = (b^2+a*c)*Q δ D := by
  simp only [vec, Q_add, Q_smul, B_add_left, B_smul_left, B_smul_right, f.qt, f.hR,
    f.td, f.tr, f.dr]
  ring

def point : Option k → V k
  | none => f.T
  | some t => f.vec (t^2) t 1

lemma parameter [Finite k] {z : V k} (hz : B z D = 0) (hq : Q δ z = 0) :
    ∃ p : Option k, ∃ c : k, z = c • f.point p := by
  obtain ⟨a,b,c,rfl⟩ := f.in_plane hz
  rw [f.qvec] at hq
  have h : b^2 = a*c := CharTwo.add_eq_zero.mp ((mul_eq_zero.mp hq).resolve_right f.nd)
  by_cases hc : c = 0
  · have hb : b = 0 := by simpa [hc] using h
    exact ⟨none,a,by simp [point, vec, hc, hb]⟩
  · have hh : c * (b/c)^2 = a := by
      field_simp
      exact h.trans (mul_comm _ _)
    refine ⟨some (b/c), c, ?_⟩
    simp only [point, vec, smul_add, smul_smul, hh, mul_div_cancel₀ _ hc, one_smul]


lemma parameters [Finite k] {n : ℕ} (x : Fin n → Cone δ) (hi : Function.Injective x)
    (hx : ∀ i, B (x i).val A = 1) (hz : ∀ i, B (x i).val D = 0) :
    ∃ p : Fin n → Option k, Function.Injective p ∧
      ∀ i, ∃ t : k, t ≠ 0 ∧ (x i).val = t • f.point (p i) := by
  choose p t ht using fun i => f.parameter (hz i) (x i).property.2
  refine ⟨p, ?_, ?_⟩
  · intro i j hij
    apply hi
    apply Subtype.ext
    have h1 := hx i
    have h2 := hx j
    rw [ht i, hij, B_smul_left] at h1
    rw [ht j, B_smul_left] at h2
    have hn : B (f.point (p j)) A ≠ 0 := by
      intro h
      rw [h,mul_zero] at h1
      exact zero_ne_one h1
    have he := mul_right_cancel₀ hn (h1.trans h2.symm)
    rw [ht i, ht j, hij, he]
  · intro i
    refine ⟨t i, ?_, ht i⟩
    intro h
    apply (x i).property.1
    rw [ht i, h, zero_smul]

lemma perp [Finite k] {z : V k} (ht : B f.T z = 0) (hd : B D z = 0) (hr : B f.R z = 0) :
    ∃ b : k, z = b • D := by
  obtain ⟨a,b,c,rfl⟩ := f.in_plane ((B_symm _ _).trans hd)
  simp only [vec, B_add_right, B_smul_right, B_self, f.td, f.tr, f.rt, f.hRD,
    mul_zero, zero_add, add_zero] at ht hr
  have hc := (mul_eq_zero.mp ht).resolve_right f.nd
  have ha := (mul_eq_zero.mp hr).resolve_right f.nd
  exact ⟨b, by simp [vec, ha, hc]⟩

end Frame
end Separation
