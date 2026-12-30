import Separation.Linear

set_option autoImplicit false
namespace Separation
variable {k : Type*} [Field k] [CharP k 2] {δ : k}

theorem exists_good (k : Type*) [Field k] [CharP k 2] [Finite k] : ∃ δ : k, Good δ := by
  classical
  have hn : ¬ Function.Surjective (fun z : k => z^2 + z) := by
    intro hs
    have hi := Finite.injective_iff_surjective.mpr hs
    have he : (0 : k)^2 + 0 = (1 : k)^2 + 1 := by simp [CharTwo.add_self_eq_zero]
    exact zero_ne_one (hi he)
  simp only [Function.Surjective, not_forall] at hn
  obtain ⟨δ, hd⟩ := hn
  refine ⟨δ, ?_⟩
  intro x y h
  by_cases hy : y = 0
  · subst y
    simp [nm] at h
    exact ⟨h, rfl⟩
  · exfalso
    apply hd
    refine ⟨x/y, ?_⟩
    dsimp [nm] at h
    field_simp
    linear_combination (norm := (ring_nf; simp [CharTwo.two_eq_zero])) h

omit [CharP k 2] in
lemma null_zero_b (hg : Good δ) {x : V k} (hq : Q δ x = 0) (hb : x.1.2 = 0) :
    x.1.1 = 0 ∧ x.2.2 = 0 := by
  apply hg
  simpa [Q, hb] using hq

theorem proportional (hg : Good δ) {x y : V k} (hx : Null δ x) (hy : Null δ y)
    (hb : B x y = 0) : ∃ t : k, y = t • x := by
  by_cases hxb : x.1.2 = 0
  · obtain ⟨ha, hd⟩ := null_zero_b hg hx.2 hxb
    have hc : x.2.1 ≠ 0 := by
      intro hc
      apply hx.1
      ext <;> simp_all
    have hyb : y.1.2 = 0 := by
      simpa [B, ha, hd, hxb, hc] using hb
    obtain ⟨hya, hyd⟩ := null_zero_b hg hy.2 hyb
    refine ⟨y.2.1 / x.2.1, ?_⟩
    ext <;> simp [ha, hd, hxb, hya, hyd, hyb, smul_eq_mul, hc]
  · let w : V k := x.1.2 • y + y.1.2 • x
    have hwq : Q δ w = 0 := by
      simp [w, Q_add, Q_smul, hx.2, hy.2, B_smul_left, B_smul_right, B_symm y x, hb]
    have hwb : w.1.2 = 0 := by
      simp [w, smul_eq_mul, mul_comm, CharTwo.add_self_eq_zero]
    obtain ⟨hwa, hwd⟩ := null_zero_b hg hwq hwb
    have hwB : B x w = 0 := by
      simp [w, B_add_right, B_smul_right, hb]
    have hwc : w.2.1 = 0 := by
      simpa [B, hwa, hwd, hwb, hxb] using hwB
    have hw : w = 0 := by ext <;> assumption
    have he : x.1.2 • y = y.1.2 • x := CharTwo.add_eq_zero.mp hw
    refine ⟨y.1.2 / x.1.2, ?_⟩
    have he' := congrArg (fun z : V k => x.1.2⁻¹ • z) he
    simpa [smul_smul, hxb, div_eq_mul_inv, mul_comm] using he'


private def coneParam (δ : k) : (((k × k) × {b : k // b ≠ 0}) ⊕ {c : k // c ≠ 0}) → Cone δ
  | Sum.inl ((a,d),b) => ⟨((a,b.val),(nm δ a d / b.val + d,d)), by
      constructor
      · intro h
        exact b.property (congrArg (fun x : V k => x.1.2) h)
      · dsimp [Q]
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
        field_simp
        simp [b.property, CharTwo.add_self_eq_zero]⟩
  | Sum.inr c => ⟨((0,0),(c.val,0)), by
      constructor
      · intro h
        exact c.property (congrArg (fun x : V k => x.2.1) h)
      · simp [Q,nm]⟩

private theorem coneParam_bijective (hg : Good δ) : Function.Bijective (coneParam δ) := by
  constructor
  · intro p q he
    cases p with
    | inl p =>
      cases q with
      | inl q =>
        have ha := congrArg (fun x : Cone δ => x.val.1.1) he
        have hb := congrArg (fun x : Cone δ => x.val.1.2) he
        have hd := congrArg (fun x : Cone δ => x.val.2.2) he
        apply congrArg Sum.inl
        apply Prod.ext
        · exact Prod.ext ha hd
        · exact Subtype.ext hb
      | inr q =>
        have hb := congrArg (fun x : Cone δ => x.val.1.2) he
        exact (p.2.property hb).elim
    | inr p =>
      cases q with
      | inl q =>
        have hb := congrArg (fun x : Cone δ => x.val.1.2) he
        exact (q.2.property hb.symm).elim
      | inr q =>
        apply congrArg Sum.inr
        apply Subtype.ext
        exact congrArg (fun x : Cone δ => x.val.2.1) he
  · intro x
    by_cases hb : x.val.1.2 = 0
    · obtain ⟨ha,hd⟩ := null_zero_b hg x.property.2 hb
      have hc : x.val.2.1 ≠ 0 := by
        intro hc
        apply x.property.1
        ext <;> simp_all
      refine ⟨Sum.inr ⟨x.val.2.1,hc⟩, ?_⟩
      apply Subtype.ext
      ext <;> simp [coneParam, ha,hd,hb]
    · refine ⟨Sum.inl ((x.val.1.1,x.val.2.2),⟨x.val.1.2,hb⟩), ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · dsimp [coneParam]
          have hq := x.property.2
          dsimp [Q] at hq
          field_simp
          linear_combination (norm := (ring_nf; simp [CharTwo.two_eq_zero])) hq
        · rfl

theorem cone_card (hg : Good δ) [Fintype k] :
    Nat.card (Cone δ) = (Fintype.card k - 1) * ((Fintype.card k)^2 + 1) := by
  classical
  have he := Nat.card_congr (Equiv.ofBijective (coneParam δ) (coneParam_bijective hg))
  have hc : Fintype.card {b : k // b ≠ 0} = Fintype.card k - 1 := by
    simp [Fintype.card_subtype_compl]
  rw [← he, Nat.card_eq_fintype_card]
  simp only [Fintype.card_sum, Fintype.card_prod, hc]
  ring

end Separation
