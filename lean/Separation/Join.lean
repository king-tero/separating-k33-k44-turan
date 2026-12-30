import Separation.Base
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false
namespace Separation

def MixedFree {α : Type*} (C D : α → α → Prop) : Prop :=
  ∀ (x : Fin 4 → α), Function.Injective x → ∀ a b c d, a ≠ b → c ≠ d →
    (∀ i, C (x i) a) → (∀ i, C (x i) b) →
    (∀ i, D (x i) c) → (∀ i, D (x i) d) → False

theorem free_transfer {α : Type*} {C D : α → α → Prop} (f : α ≃ α)
    (heq : ∀ x y, C (f x) (f y) ↔ D x y) (hc : Free 3 C) : Free 3 D := by
  intro x y hx hy h
  exact hc (f ∘ x) (f ∘ y) (f.injective.comp hx) (f.injective.comp hy)
    (fun i j => (heq _ _).mpr (h i j))


private theorem at_most_two {α : Type*} {C : α → α → Prop} (hc : Free 3 C)
    (x : Fin 4 → α) (hx : Function.Injective x) (s : Finset α)
    (h : ∀ z ∈ s, ∀ i, C (x i) z) : s.card ≤ 2 := by
  classical
  by_contra! hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 3) (β := ↥s)
    (by simpa using (show 3 ≤ s.card by omega))
  exact hc (x ∘ Fin.castSucc) (Subtype.val ∘ e)
    (hx.comp (Fin.castSucc_injective 3)) (Subtype.val_injective.comp e.injective)
    (fun i j => h _ (e j).property (Fin.castSucc i))

theorem free_join {α : Type*} {C D : α → α → Prop}
    (hc : Free 3 C) (hd : Free 3 D) (hm : MixedFree C D) : Free 4 (joinR C D) := by
  classical
  intro x y hx hy h
  let S := Finset.univ.image y
  have hS : S.card = 4 := by simp [S, Finset.card_image_of_injective _ hy]
  have hcols : ∀ z ∈ S, ∀ i, joinR C D (x i) z := by
    intro z hz i
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
    exact h i j
  have hL : ∀ z ∈ S.toLeft, ∀ i, C (x i) z :=
    fun z hz => hcols _ (Finset.mem_toLeft.mp hz)
  have hR : ∀ z ∈ S.toRight, ∀ i, D (x i) z :=
    fun z hz => hcols _ (Finset.mem_toRight.mp hz)
  have hsum := S.card_toLeft_add_card_toRight
  have h₁ := at_most_two hc x hx S.toLeft hL
  have h₂ := at_most_two hd x hx S.toRight hR
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (show 1 < S.toLeft.card by omega)
  obtain ⟨c,hc',d,hd',hcd⟩ := Finset.one_lt_card.mp (show 1 < S.toRight.card by omega)
  exact hm x hx a b c d hab hcd (hL a ha) (hL b hb) (hR c hc') (hR d hd')

end Separation
