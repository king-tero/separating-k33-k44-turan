import Separation.Incidence
import Separation.Degree
import Mathlib.FieldTheory.Finite.GaloisField

set_option autoImplicit false

namespace Separation

/-- The order of the nonzero elliptic cone. -/
def size (q : ℕ) : ℕ := (q - 1) * (q^2 + 1)

theorem permuted_degree {α : Type*} (C : α → α → Prop) {d : ℕ}
    (hC : ∀ y, Nat.card {x // C x y} = d) (π : Equiv.Perm α) (y : α) :
    Nat.card {x // C (π x) y} = d := by
  let e : {x // C (π x) y} ≃ {x // C x y} := {
    toFun x := ⟨π x.val, x.property⟩
    invFun z := ⟨π.symm z.val, by simpa using z.property⟩
    left_inv x := Subtype.ext (π.symm_apply_apply _)
    right_inv z := Subtype.ext (π.apply_symm_apply _)
  }
  exact (Nat.card_congr e).trans (hC y)

/-- The two neighbourhood systems on one common row set. -/
theorem two_systems (q : ℕ) (hq : ∃ m : ℕ, 0 < m ∧ q = 2^m) :
    ∃ (C : Fin (size q) → Fin (size q) → Prop) (π : Equiv.Perm (Fin (size q))),
      (∀ ⦃x y⦄, C x y → C y x) ∧ (∀ x, ¬ C x x) ∧
      (∀ y, Nat.card {x // C x y} = q^2) ∧ Free 3 C ∧
      Free 4 (joinR C (fun x y => C (π x) y)) := by
  classical
  obtain ⟨m,hm,hq⟩ := hq
  let k := GaloisField 2 m
  let _ : Fintype k := Fintype.ofFinite k
  have hc : Fintype.card k = q := by
    rw [← Nat.card_eq_fintype_card, hq]
    exact GaloisField.card 2 m hm.ne'
  obtain ⟨δ,hδ⟩ := exists_good k
  have hcard : Fintype.card (Cone δ) = size q := by
    rw [← Nat.card_eq_fintype_card, cone_card hδ, hc]
    rfl
  let e := (Fintype.equivFinOfCardEq hcard).symm
  obtain ⟨f,hf⟩ := norm_equiv hδ
  let C := fun x y => traceTest δ (e x) (e y)
  let π := e.trans (f.trans e.symm)
  refine ⟨C, π, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    exact (B_symm _ _).trans h
  · intro x h
    exact zero_ne_one ((B_self (e x).val).symm.trans h)
  · intro y
    let r : {x // C x y} ≃ {z // traceTest δ z (e y)} := {
      toFun x := ⟨e x.val, x.property⟩
      invFun z := ⟨e.symm z.val, by simpa [C] using z.property⟩
      left_inv x := Subtype.ext (e.symm_apply_apply _)
      right_inv z := Subtype.ext (e.apply_symm_apply _)
    }
    rw [Nat.card_congr r, trace_degree hδ, hc]
  · intro x y hx hy h
    exact trace_free hδ _ _ (e.injective.comp hx) (e.injective.comp hy) h
  · intro x y hx hy h
    let v := Equiv.sumCongr e (e.trans f.symm)
    apply both_free hδ _ _ (e.injective.comp hx) (v.injective.comp hy)
    intro i j
    have he := h i j
    simp only [Function.comp_apply]
    cases ha : y j with
    | inl b =>
      rw [ha] at he
      exact he
    | inr b =>
      rw [ha] at he
      change B (e (π (x i))).val (e b).val = 1 at he
      change N δ (e (x i)).val (f.symm (e b)).val = 1
      rw [← hf, f.apply_symm_apply]
      simpa [π] using he

end Separation
