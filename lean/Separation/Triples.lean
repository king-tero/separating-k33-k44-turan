import Separation.Base
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Linarith

set_option autoImplicit false
namespace Separation
open scoped BigOperators

private lemma cube_sub_two_le (c : ℕ) : (c-2)^3 ≤ c.descFactorial 3 := by
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero]
  have h1 : c-2 ≤ c-1 := Nat.sub_le_sub_left (by decide) c
  have h2 : c-2 ≤ c := Nat.sub_le c 2
  calc
    (c-2)^3 = (c-2)*((c-2)*(c-2)) := by ring
    _ ≤ (c-2)*((c-1)*c) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
    _ = (c-2)*((c-1)*((c-0)*1)) := by simp

theorem common_cube_sum_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (R : α → β → Prop) [DecidableRel R] (hf : Free 3 R) (i : α) :
    (∑ x ∈ Finset.univ.filter (fun x => x ≠ i),
      ((Finset.univ.filter (fun j => R i j ∧ R x j)).card - 2)^3) ≤
      ((Finset.univ.filter (R i)).card)^3 := by
  classical
  let S (x : α) := Finset.univ.filter (fun j => R i j ∧ R x j)
  let N := Finset.univ.filter (R i)
  let A := {x : α // x ≠ i}
  let T := (x : A) × (Fin 3 ↪ ↥(S x.val))
  let f : T → (Fin 3 → ↥N) := fun t j =>
    ⟨(t.2 j).val, by simpa [N] using (Finset.mem_filter.mp (t.2 j).property).2.1⟩
  have hinj : Function.Injective f := by
    rintro ⟨x,u⟩ ⟨y,v⟩ he
    have hxy : x = y := by
      apply Subtype.ext
      by_contra hne
      have hx := x.property
      have hy := y.property
      apply hf ![i,x.val,y.val] (fun j => (u j).val)
      · intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all [A]
      · exact Subtype.val_injective.comp u.injective
      · intro a b
        have hu := (Finset.mem_filter.mp (u b).property).2
        have hv := (Finset.mem_filter.mp (v b).property).2
        have huv : (u b).val = (v b).val := congrArg Subtype.val (congrFun he b)
        fin_cases a
        · exact hu.1
        · exact hu.2
        · simpa [huv] using hv.2
    subst y
    congr 1
    apply Function.Embedding.ext
    intro j
    apply Subtype.ext
    exact congrArg (fun z : ↥N => z.val) (congrFun he j)
  have hcard := Fintype.card_le_of_injective f hinj
  have hsum : (∑ x : A, (S x.val).card.descFactorial 3) ≤ N.card^3 := by
    simpa [T, Fintype.card_sigma, Fintype.card_fun, Fintype.card_coe] using hcard
  calc
    _ = ∑ x : A, ((S x.val).card - 2)^3 := by
      simp [A, S, ← Finset.sum_subtype_eq_sum_filter]
    _ ≤ ∑ x : A, (S x.val).card.descFactorial 3 := by
      exact Finset.sum_le_sum (fun x _ => cube_sub_two_le _)
    _ ≤ N.card^3 := hsum
end Separation
