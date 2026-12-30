import Separation.Elliptic
import Mathlib.Tactic.Linarith

set_option autoImplicit false
namespace Separation
variable {k : Type*} [Field k] [CharP k 2] {δ : k}

private def scaleCone (t : {t : k // t ≠ 0}) (x : Cone δ) : Cone δ :=
  ⟨t.val • x.val, by
    constructor
    · intro he
      apply x.property.1
      have h := congrArg (fun z : V k => t.val⁻¹ • z) he
      simpa [smul_smul,t.property] using h
    · simp [Q_smul,x.property.2]⟩

private def degreeParam (y : Cone δ) :
    ({t : k // t ≠ 0} ⊕ ({x : Cone δ // traceTest δ x y} × {t : k // t ≠ 0})) → Cone δ
  | .inl t => scaleCone t y
  | .inr p => scaleCone p.2 p.1.val

private theorem degreeParam_bijective (hg : Good δ) (y : Cone δ) :
    Function.Bijective (degreeParam y) := by
  constructor
  · intro p q he
    have hb := congrArg (fun z : Cone δ => B z.val y.val) he
    cases p with
    | inl p =>
      cases q with
      | inl q =>
        apply congrArg Sum.inl
        apply Subtype.ext
        have hv := congrArg Subtype.val he
        change p.val • y.val = q.val • y.val at hv
        exact (smul_left_injective k y.property.1) hv
      | inr q =>
        have hq := q.1.property
        change B (p.val • y.val) y.val = B (q.2.val • q.1.val.val) y.val at hb
        simp only [B_smul_left,B_self,mul_zero] at hb
        change B q.1.val.val y.val = 1 at hq
        rw [hq,mul_one] at hb
        exact (q.2.property hb.symm).elim
    | inr p =>
      cases q with
      | inl q =>
        have hp := p.1.property
        change B (p.2.val • p.1.val.val) y.val = B (q.val • y.val) y.val at hb
        simp only [B_smul_left,B_self,mul_zero] at hb
        change B p.1.val.val y.val = 1 at hp
        rw [hp,mul_one] at hb
        exact (p.2.property hb).elim
      | inr q =>
        have hp := p.1.property
        have hq := q.1.property
        change B p.1.val.val y.val = 1 at hp
        change B q.1.val.val y.val = 1 at hq
        change B (p.2.val • p.1.val.val) y.val = B (q.2.val • q.1.val.val) y.val at hb
        simp only [B_smul_left,hp,hq,mul_one] at hb
        apply congrArg Sum.inr
        apply Prod.ext
        · apply Subtype.ext
          apply Subtype.ext
          have hv := congrArg Subtype.val he
          change p.2.val • p.1.val.val = q.2.val • q.1.val.val at hv
          rw [← hb] at hv
          have hc := congrArg (fun z : V k => p.2.val⁻¹ • z) hv
          simpa [smul_smul,p.2.property] using hc
        · exact Subtype.ext hb
  · intro z
    by_cases hb : B z.val y.val = 0
    · obtain ⟨t,ht⟩ := proportional hg y.property z.property (by rwa [B_symm])
      have hn : t ≠ 0 := by
        intro he
        apply z.property.1
        simpa [he] using ht
      refine ⟨Sum.inl ⟨t,hn⟩, ?_⟩
      exact Subtype.ext ht.symm
    · let b : {t : k // t ≠ 0} := ⟨B z.val y.val,hb⟩
      let x := scaleCone ⟨b.val⁻¹, inv_ne_zero b.property⟩ z
      have hx : traceTest δ x y := by
        change B (b.val⁻¹ • z.val) y.val = 1
        rw [B_smul_left]
        exact inv_mul_cancel₀ hb
      refine ⟨Sum.inr (⟨x,hx⟩,b), ?_⟩
      apply Subtype.ext
      change b.val • (b.val⁻¹ • z.val) = z.val
      simp [smul_smul,b.property]

theorem trace_degree [Fintype k] (hg : Good δ) (y : Cone δ) :
    Nat.card {x : Cone δ // traceTest δ x y} = (Fintype.card k)^2 := by
  classical
  have he := Nat.card_congr (Equiv.ofBijective (degreeParam y) (degreeParam_bijective hg y))
  have hc : Fintype.card {b : k // b ≠ 0} = Fintype.card k - 1 := by
    simp [Fintype.card_subtype_compl]
  simp only [Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_prod,hc] at he
  have hcone := cone_card hg
  rw [Nat.card_eq_fintype_card] at hcone
  rw [hcone] at he
  have hq : 1 < Fintype.card k := Fintype.one_lt_card
  rw [Nat.card_eq_fintype_card]
  have hm : (Fintype.card k - 1) * Fintype.card {x : Cone δ // traceTest δ x y} =
      (Fintype.card k - 1) * (Fintype.card k)^2 := by
    nlinarith only [he]
  exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hq) hm

end Separation
