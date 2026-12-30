import Separation.Frame
import Separation.Norm
import Separation.Join
import Separation.Quartic

set_option autoImplicit false

namespace Separation

variable {k : Type*} [Field k] [CharP k 2] {δ : k}

namespace Frame
variable {A D : V k} (f : Frame δ A D)

omit [CharP k 2] in
lemma eval_trace (z : V k) (p : Option k) :
    B (f.point p) z = eval2 (B f.T z) (B D z) (B f.R z) p := by
  cases p with
  | none => rfl
  | some t =>
    simp only [point, vec, B_add_left, B_smul_left, one_mul, eval2]
    ring

lemma trace_rigidity [Finite k] (ha : Q δ A = 0) {C : V k} (hc : Q δ C = 0)
    (p : Fin 3 → Option k) (hi : Function.Injective p)
    (hpc : ∀ i, B (f.point (p i)) (A+C) = 0) : C = A ∨ C = A+D := by
  simp only [eval_trace] at hpc
  obtain ⟨ht, hd, hr⟩ := zero_quad _ _ _ p hi hpc
  obtain ⟨b,hb⟩ := f.perp ht hd hr
  have h : C = A + b • D := by
    rw [← hb]
    ext <;> simp [CharTwo.add_cancel_left]
  rw [h, Q_add, Q_smul, B_smul_right, ha, f.hAD, zero_add, ← add_mul] at hc
  have h0 := (mul_eq_zero.mp hc).resolve_right f.nd
  rw [sq] at h0
  have he : b*(b+1) = 0 := by simpa [mul_add] using h0
  rcases mul_eq_zero.mp he with h1 | h1
  · left
    simpa [h1] using h
  · right
    simpa [CharTwo.add_eq_zero.mp h1] using h

end Frame

theorem trace_free [Finite k] (hg : Good δ) : Free 3 (traceTest δ) := by
  intro x y hx hy hadj
  have a := hy.ne (show (0 : Fin 3) ≠ 1 by decide)
  obtain ⟨f⟩ := two_columns hg a (hx.ne (show (0 : Fin 3) ≠ 1 by decide))
    (hadj 0 0) (hadj 0 1) (hadj 1 0) (hadj 1 1)
  unfold traceTest at hadj
  obtain ⟨p, hp, h⟩ := f.parameters x hx (fun i => hadj i 0)
    (fun i => by rw [B_add_right, hadj i 0, hadj i 1, CharTwo.add_self_eq_zero])
  have hpc : ∀ i, B (f.point (p i)) ((y 0).val+(y 2).val) = 0 := by
    intro i
    obtain ⟨c,hc,he⟩ := h i
    have h0 : B (x i).val ((y 0).val+(y 2).val) = 0 := by
      rw [B_add_right, hadj i 0, hadj i 2, CharTwo.add_self_eq_zero]
    rw [he, B_smul_left] at h0
    exact (mul_eq_zero.mp h0).resolve_left hc
  rcases f.trace_rigidity (y 0).property.2 (y 2).property.2 p hp hpc with h1 | h1
  · exact (by decide : (2 : Fin 3) ≠ 0) (hy (Subtype.ext h1))
  · have h2 : (y 0).val + ((y 0).val+(y 1).val) = (y 1).val := by
      ext <;> simp [CharTwo.add_cancel_left]
    exact (by decide : (2 : Fin 3) ≠ 1) (hy (Subtype.ext (h1.trans h2)))

lemma N_smul (a : k) (x z : V k) : N δ (a • x) z = a^2 * N δ x z := by
  simpa [nm] using N_jmul δ a 0 x z

lemma N_self (x : V k) : N δ x x = 0 := by rw [← normMap_B, B_self]

namespace Frame
variable {A D : V k} (f : Frame δ A D)

def c₂ (z : V k) : k := N δ D z + cross δ z f.T f.R + B D A ^ 2
def c₁ (z : V k) : k := cross δ z D f.R
def c₀ (z : V k) : k := N δ f.R z + B f.R A ^ 2

lemma eval_norm (z : V k) (p : Option k) :
    N δ (f.point p) z + B (f.point p) A ^ 2 =
      eval4 (nm δ f.u 1 * N δ D z + B f.T A ^ 2) (N δ D z) (f.c₂ z)
        (f.c₁ z) (f.c₀ z) p := by
  cases p with
  | none =>
    change N δ (f.u • D + J δ D) z + _ = nm δ f.u 1 * N δ D z + B f.T A ^ 2
    have he := N_jmul δ f.u 1 D z
    rw [one_smul] at he
    rw [he]
    rfl
  | some s =>
    have he := N_pencil δ f.u (s^2) s 1 D f.R z
    dsimp only [point, vec, T]
    rw [he]
    simp only [B_add_left, B_smul_left, CharTwo.add_sq, eval4, c₂, c₁, c₀, T]
    ring_nf
    simp [CharTwo.two_eq_zero]

lemma norm_rigidity [Finite k] {z z' : V k} (p : Fin 4 → Option k)
    (hi : Function.Injective p)
    (h : ∀ i, N δ (f.point (p i)) z + B (f.point (p i)) A ^ 2 = 0)
    (h' : ∀ i, N δ (f.point (p i)) z' + B (f.point (p i)) A ^ 2 = 0) :
    ∀ y : V k, B y D = 0 → N δ y z = N δ y z' := by
  simp only [f.eval_norm] at h h'
  obtain ⟨hb,hc,hd,he⟩ := equal_quartics _ _ _ _ _ _ _ _ _ _ (pow_ne_zero 2 f.ta) p hi h h'
  simp only [c₂, c₀, c₁, hb, add_left_cancel_iff, add_right_cancel_iff] at hc hd he
  intro y hy
  obtain ⟨a,b,c,rfl⟩ := f.in_plane hy
  dsimp only [T] at hc
  simp only [vec, T, N_pencil, hb, hc, hd, he]

end Frame

lemma norm_root {x z : Cone δ} {A y : V k} {t : k}
    (ht : t ≠ 0) (he : x.val = t • y) (hxa : B x.val A = 1)
    (hxz : normTest δ x z) : N δ y z.val + B y A ^ 2 = 0 := by
  unfold normTest at hxz
  rw [he, N_smul] at hxz
  rw [he, B_smul_left] at hxa
  rw [CharTwo.add_eq_zero]
  apply mul_left_cancel₀ (pow_ne_zero 2 ht)
  rw [hxz, ← mul_pow, hxa, one_pow]

theorem mixed_free [Finite k] (hg : Good δ) :
    MixedFree (traceTest δ) (normTest δ) := by
  intro x hx a b c d hab hcd ha hb hc hd
  obtain ⟨f⟩ := two_columns hg hab (hx.ne (show (0 : Fin 4) ≠ 1 by decide))
    (ha 0) (hb 0) (ha 1) (hb 1)
  unfold traceTest at ha hb
  obtain ⟨p,hp,h⟩ := f.parameters x hx ha
    (fun i => by rw [B_add_right, ha i, hb i, CharTwo.add_self_eq_zero])
  have hroot (z : Cone δ) (hz : ∀ i, normTest δ (x i) z) (i : Fin 4) :
      N δ (f.point (p i)) z.val + B (f.point (p i)) a.val ^ 2 = 0 := by
    obtain ⟨t,ht,he⟩ := h i
    exact norm_root ht he (ha i) (hz i)
  have he := f.norm_rigidity p hp (hroot c hc) (hroot d hd)
  obtain ⟨r,s,hne,ho⟩ := rotate_into δ (a.val+b.val) c.val
  have hu := he _ ((B_symm _ _).trans ho)
  rw [N_jmul, N_jmul, N_self, mul_zero] at hu
  have hn : nm δ r s ≠ 0 := by
    intro hz
    obtain ⟨hr,hs⟩ := hg r s hz
    exact hne.elim (fun h => h hr) (fun h => h hs)
  have hz := (mul_eq_zero.mp hu.symm).resolve_left hn
  obtain ⟨l,hl⟩ := proportional hg c.property d.property (hg _ _ hz).2
  have h0 := hd 0
  unfold normTest at h0 hc
  have ns (z w : V k) : N δ z w = N δ w z := by
    unfold N
    rw [B_symm, H_symm]
  rw [hl, ns, N_smul, ns, hc 0, mul_one] at h0
  have hl1 : l = 1 := by
    apply frobenius_inj k 2
    change l^2 = (1:k)^2
    rwa [one_pow]
  exact hcd (Subtype.ext (by simpa [hl1] using hl.symm))

theorem both_free [Finite k] (hg : Good δ) :
    Free 4 (joinR (traceTest δ) (normTest δ)) := by
  obtain ⟨f, hf⟩ := norm_equiv hg
  refine free_join (trace_free hg) (free_transfer f ?_ (trace_free hg)) (mixed_free hg)
  intro x y
  simp only [traceTest, normTest, hf]

end Separation
