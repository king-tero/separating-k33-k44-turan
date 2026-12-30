import Separation.Base

set_option autoImplicit false

namespace Separation

variable {k : Type*} [Field k]

theorem B_symm (x y : V k) : B x y = B y x := by unfold B; ring

theorem B_add_left (x y z : V k) : B (x + y) z = B x z + B y z := by
  simp only [B, Prod.fst_add, Prod.snd_add]
  ring

theorem B_add_right (x y z : V k) : B x (y + z) = B x y + B x z := by
  rw [B_symm, B_add_left, B_symm y, B_symm z]

theorem B_smul_left (t : k) (x y : V k) : B (t • x) y = t * B x y := by
  simp [B, smul_eq_mul]
  ring

theorem B_smul_right (t : k) (x y : V k) : B x (t • y) = t * B x y := by
  rw [B_symm, B_smul_left, B_symm y]

theorem Q_smul (δ t : k) (x : V k) : Q δ (t • x) = t ^ 2 * Q δ x := by
  simp [Q, nm, smul_eq_mul]
  ring

variable [CharP k 2]

@[simp] theorem B_self (x : V k) : B x x = 0 := by
  simp only [B]
  ring_nf
  simp [CharTwo.two_eq_zero]

theorem Q_add (δ : k) (x y : V k) : Q δ (x + y) = Q δ x + Q δ y + B x y := by
  rw [← CharTwo.add_eq_zero]
  simp only [Q, nm, B, Prod.fst_add, Prod.snd_add]
  ring_nf
  simp [CharTwo.two_eq_zero]

end Separation
