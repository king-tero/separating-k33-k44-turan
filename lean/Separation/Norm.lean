import Separation.Elliptic

set_option autoImplicit false
namespace Separation
variable {k : Type*} [Field k] [CharP k 2] {δ : k}

def normMap (x : V k) : V k :=
  ((x.1.1*x.2.1+x.1.1*x.2.2+δ*x.1.2*x.2.2, nm δ x.1.1 x.1.2),
   (nm δ x.2.1 x.2.2+(x.1.2*x.2.1+x.1.1*x.2.2), x.1.2*x.2.1+x.1.1*x.2.2))

lemma normMap_Q (x : V k) : Q δ (normMap (δ := δ) x) = 0 := by
  simp only [normMap, Q, nm]
  have h4 : (4 : k) = 0 := by
    calc (4 : k) = 2 * 2 := by ring
         _ = 0 := by rw [CharTwo.two_eq_zero]; ring
  ring_nf
  simp [CharTwo.two_eq_zero, h4]

lemma normMap_B (x y : V k) : B (normMap (δ := δ) x) (normMap (δ := δ) y) = N δ x y := by
  simp only [normMap, B, N, H, nm]
  have h3 : (3 : k) = 1 := by
    calc (3 : k) = 2 + 1 := by ring
         _ = 1 := by rw [CharTwo.two_eq_zero]; ring
  have h4 : (4 : k) = 0 := by
    calc (4 : k) = 2 * 2 := by ring
         _ = 0 := by rw [CharTwo.two_eq_zero]; ring
  ring_nf
  simp [CharTwo.two_eq_zero, h3, h4]

omit [CharP k 2] in
lemma normMap_ne (hg : Good δ) {x : V k} (hx : x ≠ 0) : normMap (δ := δ) x ≠ 0 := by
  intro h
  have hr := congrArg (fun z : V k => z.1.2) h
  have hs := congrArg (fun z : V k => z.2.1 + z.2.2) h
  simp only [normMap, Prod.fst_zero, Prod.snd_zero] at hr hs
  have hab := hg _ _ hr
  have hcd : nm δ x.2.1 x.2.2 = 0 := by
    simpa [hab.1, hab.2] using hs
  have hcd := hg _ _ hcd
  apply hx
  exact Prod.ext (Prod.ext hab.1 hab.2) (Prod.ext hcd.1 hcd.2)

def phi (hg : Good δ) (x : Cone δ) : Cone δ :=
  ⟨normMap x.val, normMap_ne hg x.property.1, normMap_Q x.val⟩

lemma phi_B (hg : Good δ) (x y : Cone δ) : B (phi hg x).val (phi hg y).val = N δ x.val y.val := normMap_B _ _

omit [CharP k 2] in
lemma normMap_smul (t : k) (x : V k) : normMap (δ := δ) (t • x) = t^2 • normMap (δ := δ) x := by
  ext <;> simp [normMap, nm, smul_eq_mul] <;> ring

lemma phi_injective (hg : Good δ) : Function.Injective (phi hg) := by
  intro x y h
  have hn : N δ x.val y.val = 0 := by
    rw [← phi_B hg, h, B_self]
  have hb : B x.val y.val = 0 := (hg _ _ hn).2
  obtain ⟨t, ht⟩ := proportional hg x.property y.property hb
  have he : (1 : k) • normMap (δ := δ) x.val = t^2 • normMap (δ := δ) x.val := by
    simpa only [one_smul, phi, ht, normMap_smul] using congrArg Subtype.val h
  have ht2 : (1 : k) = t^2 := smul_left_injective k (normMap_ne hg x.property.1) he
  have ht1 : t = 1 := CharTwo.sq_injective (by simpa using ht2.symm)
  apply Subtype.ext
  simpa [ht1] using ht.symm

theorem norm_equiv [Finite k] (hg : Good δ) :
    ∃ f : Cone δ ≃ Cone δ, ∀ x y, B (f x).val (f y).val = N δ x.val y.val := by
  classical
  let f := Equiv.ofBijective (phi hg) ⟨phi_injective hg, Finite.injective_iff_surjective.mp (phi_injective hg)⟩
  exact ⟨f, phi_B hg⟩
end Separation
