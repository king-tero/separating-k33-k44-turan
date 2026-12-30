import Separation.Base
import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Separation
variable {α β : Type*}

def matchingRel (C D : α → α → Prop) (e : β → α) (M : SimpleGraph β) :
    α ⊕ β → α ⊕ β → Prop
  | .inl x, .inl y => C x y
  | .inl x, .inr y => D x (e y)
  | .inr x, .inl y => D y (e x)
  | .inr x, .inr y => M.Adj x y

def matchingGraph (C D : α → α → Prop) (e : β → α) (M : SimpleGraph β)
    (hs : ∀ ⦃x y⦄, C x y → C y x) (hl : ∀ x, ¬ C x x) : SimpleGraph (α ⊕ β) where
  Adj := matchingRel C D e M
  symm := ⟨by
    intro x y
    cases x <;> cases y <;> simp_all [matchingRel]
    exact M.adj_symm⟩
  loopless := ⟨by intro x; cases x <;> simp_all [matchingRel]⟩

lemma matching_free_rel (C D : α → α → Prop) (e : β ↪ α) (M : SimpleGraph β)
    (hs : ∀ ⦃x y⦄, C x y → C y x)
    (hm : ∀ b c c', M.Adj b c → M.Adj b c' → c = c')
    (h3 : Free 3 C) (h4 : Free 4 (joinR C D)) : Free 4 (matchingRel C D e M) := by
  classical
  have oneSide (x y : Fin 4 → α ⊕ β) (hx : Function.Injective x)
      (hy : Function.Injective y) (hxy : ∀ i j, matchingRel C D e M (x i) (y j))
      (hc : ∀ i, ∃ a, x i = Sum.inl a) : False := by
    choose a ha using hc
    apply h4 a (fun j => Sum.map id e (y j))
    · intro i j hij
      apply hx
      rw [ha i, ha j, hij]
    · exact (Sum.map_injective.mpr ⟨Function.injective_id, e.injective⟩).comp hy
    · intro i j
      have h := hxy i j
      rw [ha i] at h
      cases hyy : y j <;> simpa [joinR, matchingRel, hyy] using h
  have transpose (x y : Fin 4 → α ⊕ β)
      (hxy : ∀ i j, matchingRel C D e M (x i) (y j)) :
      ∀ i j, matchingRel C D e M (y i) (x j) := by
    intro i j
    have h := hxy j i
    cases hxx : x j <;> cases hyy : y i <;> simp_all [matchingRel]
    exact M.adj_symm h
  have coreExcept (x y : Fin 4 → α ⊕ β) (hx : Function.Injective x)
      (hxy : ∀ i j, matchingRel C D e M (x i) (y j))
      (i j : Fin 4) (b c : β) (hxi : x i = Sum.inr b) (hyj : y j = Sum.inr c) :
      ∀ k : Fin 3, ∃ a, x (i.succAbove k) = Sum.inl a := by
    intro k
    cases hxk : x (i.succAbove k) with
    | inl a => exact ⟨a, rfl⟩
    | inr b' =>
      have h1 := hxy i j
      have h2 := hxy (i.succAbove k) j
      rw [hxi, hyj] at h1
      rw [hxk, hyj] at h2
      have he : b = b' := hm c b b' (M.adj_symm h1) (M.adj_symm h2)
      have hi : i.succAbove k = i := hx (by rw [hxk, hxi, he])
      exact (Fin.succAbove_ne i k hi).elim
  intro x y hx hy hxy
  by_cases hc : ∀ i, ∃ a, x i = Sum.inl a
  · exact oneSide x y hx hy hxy hc
  by_cases hd : ∀ i, ∃ a, y i = Sum.inl a
  · exact oneSide y x hy hx (transpose x y hxy) hd
  push Not at hc hd
  obtain ⟨i, hi⟩ := hc
  obtain ⟨j, hj⟩ := hd
  obtain ⟨b, hxi⟩ : ∃ b, x i = Sum.inr b := by
    cases h : x i with
    | inl a => exact (hi a h).elim
    | inr b => exact ⟨b, rfl⟩
  obtain ⟨c, hyj⟩ : ∃ c, y j = Sum.inr c := by
    cases h : y j with
    | inl a => exact (hj a h).elim
    | inr c => exact ⟨c, rfl⟩
  choose a ha using coreExcept x y hx hxy i j b c hxi hyj
  choose z hz using coreExcept y x hy (transpose x y hxy) j i c b hyj hxi
  apply h3 a z
  · intro k l h
    apply Fin.succAbove_right_injective (p := i)
    apply hx
    rw [ha k, ha l, h]
  · intro k l h
    apply Fin.succAbove_right_injective (p := j)
    apply hy
    rw [hz k, hz l, h]
  · intro k l
    have h := hxy (i.succAbove k) (j.succAbove l)
    simpa [ha k, hz l, matchingRel] using h

lemma matchingGraph_free (C D : α → α → Prop) (e : β ↪ α) (M : SimpleGraph β)
    (hs : ∀ ⦃x y⦄, C x y → C y x) (hl : ∀ x, ¬ C x x)
    (hm : ∀ b c c', M.Adj b c → M.Adj b c' → c = c')
    (h3 : Free 3 C) (h4 : Free 4 (joinR C D)) :
    (completeBipartiteGraph (Fin 4) (Fin 4)).Free (matchingGraph C D e M hs hl) := by
  intro ⟨f⟩
  apply matching_free_rel C D e M hs hm h3 h4
    (fun i => f (Sum.inl i)) (fun j => f (Sum.inr j))
  · exact f.injective.comp Sum.inl_injective
  · exact f.injective.comp Sum.inr_injective
  · intro i j
    exact f.toHom.map_adj (by simp)

set_option backward.isDefEq.respectTransparency false in
lemma twice_edges_as_sum {γ : Type*} [Fintype γ] (G : SimpleGraph γ) :
    2 * G.edgeFinset.card = ∑ v, ∑ w, if G.Adj v w then 1 else 0 := by
  classical
  rw [SimpleGraph.two_mul_card_edgeFinset]
  rw [← Fintype.sum_prod_type (f := fun z : γ × γ => if G.Adj z.1 z.2 then 1 else 0)]
  simp

set_option backward.isDefEq.respectTransparency false in
lemma matchingGraph_count [Fintype α] [Fintype β]
    (C D : α → α → Prop) (e : β ↪ α) (M : SimpleGraph β)
    (hs : ∀ ⦃x y⦄, C x y → C y x) (hl : ∀ x, ¬ C x x) (d : ℕ)
    (hC : ∀ y, Nat.card {x // C x y} = d)
    (hD : ∀ y, Nat.card {x // D x y} = d) :
    2 * (matchingGraph C D e M hs hl).edgeFinset.card =
      (Fintype.card α + 2 * Fintype.card β) * d + 2 * M.edgeFinset.card := by
  classical
  have count (R : α → Prop) :
      (∑ x, if R x then 1 else 0) = Nat.card {x // R x} := by
    simp [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]
  have hc (a : α) : (∑ x, if C a x then 1 else 0) = d := by
    simp_rw [show ∀ x, C a x ↔ C x a from fun x => ⟨fun h => hs h, fun h => hs h⟩]
    rw [count, hC]
  have hd (b : β) : (∑ x, if D x (e b) then 1 else 0) = d := by
    rw [count, hD]
  rw [twice_edges_as_sum]
  simp only [Fintype.sum_sum_type, matchingGraph, matchingRel]
  simp only [hc, hd, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]
  rw [Finset.sum_comm (f := fun a b => if D a (e b) then 1 else 0)]
  simp only [hd, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [← twice_edges_as_sum M]
  ring

abbrev ExtraVertices (r : ℕ) := (Fin (r / 2) × Bool) ⊕ Fin (r % 2)

def extraMatching (r : ℕ) : SimpleGraph (ExtraVertices r) where
  Adj x y := match x, y with
    | .inl a, .inl b => a.1 = b.1 ∧ a.2 ≠ b.2
    | _, _ => False
  symm := ⟨by
    intro x y h
    cases x with
    | inl a =>
      cases y with
      | inl b => exact ⟨h.1.symm, h.2.symm⟩
      | inr b => exact h.elim
    | inr a => cases y <;> exact h.elim⟩
  loopless := ⟨by intro x; cases x <;> simp⟩

lemma extraMatching_unique (r : ℕ) (b c c' : ExtraVertices r)
    (h : (extraMatching r).Adj b c) (h' : (extraMatching r).Adj b c') : c = c' := by
  cases b with
  | inr b => exact h.elim
  | inl b =>
    cases c with
    | inr c => exact h.elim
    | inl c =>
      cases c' with
      | inr c' => exact h'.elim
      | inl c' =>
        change b.1 = c.1 ∧ b.2 ≠ c.2 at h
        change b.1 = c'.1 ∧ b.2 ≠ c'.2 at h'
        congr 1
        apply Prod.ext
        · exact h.1.symm.trans h'.1
        · cases hb : b.2 <;> cases hc : c.2 <;> cases hc' : c'.2 <;> simp_all

lemma extraVertices_card (r : ℕ) : Fintype.card (ExtraVertices r) = r := by
  simp only [ExtraVertices, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  omega

lemma extraMatching_adj_left (r : ℕ) (a b : Fin (r / 2) × Bool) :
    (extraMatching r).Adj (Sum.inl a) (Sum.inl b) ↔ a.1 = b.1 ∧ a.2 ≠ b.2 := Iff.rfl

lemma extraMatching_adj_right (r : ℕ) (a : Fin (r % 2)) (b : ExtraVertices r) :
    ¬ (extraMatching r).Adj (Sum.inr a) b := by cases b <;> exact id

lemma extraMatching_adj_right' (r : ℕ) (a : ExtraVertices r) (b : Fin (r % 2)) :
    ¬ (extraMatching r).Adj a (Sum.inr b) := by cases a <;> exact id

set_option backward.isDefEq.respectTransparency false in
lemma extraMatching_count (r : ℕ) : (extraMatching r).edgeFinset.card = r / 2 := by
  have h := twice_edges_as_sum (extraMatching r)
  simp only [Fintype.sum_sum_type, extraMatching_adj_left,
    extraMatching_adj_right, extraMatching_adj_right'] at h
  simp only [ite_false, Finset.sum_const_zero, add_zero] at h
  simp only [Fintype.sum_prod_type] at h
  have hb (a b : Fin (r / 2)) (s : Bool) :
      (∑ t : Bool, if a = b ∧ s ≠ t then (1 : ℕ) else 0) = if a = b then 1 else 0 := by
    cases s <;> by_cases hab : a = b <;> simp [hab]
  simp_rw [hb] at h
  simp at h
  omega

theorem matching_extremal_bound [Fintype α]
    (C D : α → α → Prop) (hs : ∀ ⦃x y⦄, C x y → C y x) (hl : ∀ x, ¬ C x x)
    (d r : ℕ) (hC : ∀ y, Nat.card {x // C x y} = d)
    (hD : ∀ y, Nat.card {x // D x y} = d)
    (h3 : Free 3 C) (h4 : Free 4 (joinR C D)) (hr : r ≤ Fintype.card α) :
    (Fintype.card α + 2 * r) * d + 2 * (r / 2) ≤
      2 * SimpleGraph.extremalNumber (Fintype.card α + r)
        (completeBipartiteGraph (Fin 4) (Fin 4)) := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := ExtraVertices r) (β := α) (by simpa only [extraVertices_card] using hr)
  have h := SimpleGraph.card_edgeFinset_le_extremalNumber
    (matchingGraph_free C D e (extraMatching r) hs hl (extraMatching_unique r) h3 h4)
  have hc := matchingGraph_count C D e (extraMatching r) hs hl d hC hD
  rw [Fintype.card_sum, extraVertices_card] at h
  rw [extraVertices_card, extraMatching_count] at hc
  omega

end Separation
