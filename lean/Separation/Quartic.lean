import Separation.Base
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.ComputeDegree

set_option autoImplicit false
namespace Separation
open Polynomial
variable {k : Type*} [Field k]

def eval2 (a b c : k) : Option k → k
  | none => a
  | some x => a*x^2+b*x+c

def eval4 (a b c d e : k) : Option k → k
  | none => a
  | some x => a*x^4+b*x^3+c*x^2+d*x+e

private lemma finite_roots {n : ℕ} (p : k[X]) (x : Fin n → Option k)
    (hi : Function.Injective x) (hn : ∀ i, x i ≠ none)
    (hz : ∀ i t, x i = some t → p.eval t = 0)
    (hd : p.natDegree < n) : p = 0 := by
  let f : Fin n → k := fun i => (x i).getD 0
  have hf (i) : x i = some (f i) := by
    cases h : x i with
    | none => exact False.elim (hn i h)
    | some t => simp [f, h]
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p (f := f)
  · intro i j h
    apply hi
    rw [hf i, hf j, h]
  · intro i
    exact hz i (f i) (hf i)
  · simpa using hd

private lemma projective_roots {n : ℕ} (p : k[X]) (x : Fin (n+1) → Option k)
    (hi : Function.Injective x) (hd : p.natDegree ≤ n)
    (hz : ∀ i t, x i = some t → p.eval t = 0)
    (hinf : ∀ i, x i = none → p.coeff n = 0) : p = 0 := by
  by_cases hp : p = 0
  · exact hp
  by_cases hn : ∃ j, x j = none
  · obtain ⟨j, hj⟩ := hn
    have hdeg : p.natDegree < n := by
      have hc := hinf j hj
      have hne : p.natDegree ≠ n := by
        intro h
        have := Polynomial.leadingCoeff_ne_zero.mpr hp
        rw [← Polynomial.coeff_natDegree] at this
        rw [h, hc] at this
        exact this rfl
      omega
    apply finite_roots p (fun i => x (j.succAbove i))
      (hi.comp Fin.succAbove_right_injective) _ _ hdeg
    · intro i h
      exact Fin.succAbove_ne j i (hi (h.trans hj.symm))
    · intro i t h
      exact hz _ t h
  · apply finite_roots p x hi _ hz (by omega)
    intro i h
    exact hn ⟨i, h⟩

theorem zero_quad (a b c : k) (x : Fin 3 → Option k)
    (hi : Function.Injective x) (hz : ∀ i, eval2 a b c (x i) = 0) :
    a=0 ∧ b=0 ∧ c=0 := by
  let p : k[X] := C a * X^2 + C b * X + C c
  have hp : p = 0 := by
    apply projective_roots (n := 2) p x hi
    · dsimp [p]; compute_degree
    · intro i t h
      simpa [p, h, eval2] using hz i
    · intro i h
      simpa [p, h, eval2] using hz i
  have h0 := congrArg (fun q : k[X] => q.coeff 0) hp
  have h1 := congrArg (fun q : k[X] => q.coeff 1) hp
  have h2 := congrArg (fun q : k[X] => q.coeff 2) hp
  simpa [p] using And.intro h2 (And.intro h1 h0)

theorem equal_quartics (l0 ρ b c d e b' c' d' e' : k) (hr : ρ ≠ 0)
    (x : Fin 4 → Option k) (hi : Function.Injective x)
    (h : ∀ i, eval4 (l0*b+ρ) b c d e (x i) = 0)
    (h' : ∀ i, eval4 (l0*b'+ρ) b' c' d' e' (x i) = 0) :
    b=b' ∧ c=c' ∧ d=d' ∧ e=e' := by
  let A := l0*b+ρ
  let A' := l0*b'+ρ
  let p : k[X] := C (A'*b-A*b')*X^3 + C (A'*c-A*c')*X^2 +
    C (A'*d-A*d')*X + C (A'*e-A*e')
  have hp : p = 0 := by
    apply projective_roots (n := 3) p x hi
    · dsimp [p]; compute_degree
    · intro i t ht
      have hi0 := h i
      have hi1 := h' i
      simp only [ht, eval4] at hi0 hi1
      simp only [p, eval_add, eval_mul, eval_C, eval_pow, eval_X]
      dsimp [A, A']
      linear_combination (l0*b'+ρ)*hi0 - (l0*b+ρ)*hi1
    · intro i ht
      have hi0 := h i
      have hi1 := h' i
      simp only [ht, eval4] at hi0 hi1
      simp [p, A, A', hi0, hi1]
  have hc := congrArg (fun q : k[X] => q.coeff 3) hp
  have hb : b = b' := by
    have hh : ρ*(b-b') = 0 := by
      simp only [p, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, coeff_zero] at hc
      norm_num at hc
      dsimp [A, A'] at hc
      linear_combination hc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hr)
  subst b'
  let q : k[X] := C (c-c')*X^2 + C (d-d')*X + C (e-e')
  have hq : q = 0 := by
    apply projective_roots (n := 3) q x hi
    · dsimp [q]; compute_degree; decide
    · intro i t ht
      have hi0 := h i
      have hi1 := h' i
      simp only [ht, eval4] at hi0 hi1
      simp only [q, eval_add, eval_mul, eval_C, eval_pow, eval_X]
      linear_combination hi0 - hi1
    · intro i _
      simp only [q, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
      norm_num
  have h0 := congrArg (fun q : k[X] => q.coeff 0) hq
  have h1 := congrArg (fun q : k[X] => q.coeff 1) hq
  have h2 := congrArg (fun q : k[X] => q.coeff 2) hq
  simp only [q, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, coeff_zero] at h0 h1 h2
  norm_num at h0 h1 h2
  exact ⟨rfl, sub_eq_zero.mp h2,
    sub_eq_zero.mp h1, sub_eq_zero.mp h0⟩
end Separation
