import Separation.Linear

set_option autoImplicit false

namespace Separation

variable {k : Type*} [Field k]

def cross (δ : k) (X Y Z : V k) : k :=
  H δ X Y * B X Z + B X Y * H δ X Z

theorem H_add_left (δ : k) (X Y Z : V k) :
    H δ (X + Y) Z = H δ X Z + H δ Y Z := by
  simp only [H, Prod.fst_add, Prod.snd_add]
  ring

theorem H_smul_left (δ a : k) (Y Z : V k) : H δ (a • Y) Z = a * H δ Y Z := by
  simp [H, smul_eq_mul]
  ring

variable [CharP k 2]

theorem B_J_left (δ : k) (Y Z : V k) : B (J δ Y) Z = H δ Y Z + B Y Z := by
  rw [← CharTwo.add_eq_zero]
  simp only [B, H, J]
  ring_nf
  simp [CharTwo.two_eq_zero]

omit [CharP k 2] in
theorem H_J_left (δ : k) (Y Z : V k) : H δ (J δ Y) Z = δ * B Y Z := by
  simp only [B, H, J]
  ring

theorem N_jmul (δ a b : k) (Y Z : V k) :
    N δ (a • Y + b • J δ Y) Z = nm δ a b * N δ Y Z := by
  simp only [N, B_add_left, B_smul_left, H_add_left, H_smul_left, B_J_left, H_J_left, nm]
  rw [← CharTwo.add_eq_zero]
  ring_nf
  simp [CharTwo.two_eq_zero, show (4 : k) = 0 by
    calc (4 : k) = 2 + 2 := by ring
         _ = 0 := by simp [CharTwo.two_eq_zero]]

omit [CharP k 2] in
theorem H_symm (δ : k) (X Y : V k) : H δ X Y = H δ Y X := by
  unfold H
  ring

theorem N_pencil (δ t a b c : k) (D R Z : V k) :
    N δ (a • (t • D + J δ D) + b • D + c • R) Z =
      (a^2 * nm δ t 1 + a*b + b^2)*N δ D Z +
      a*c*cross δ Z (t • D + J δ D) R + b*c*cross δ Z D R + c^2*N δ R Z := by
  simp only [N, cross, B_add_left, B_smul_left, H_add_left, H_smul_left,
    B_J_left, H_J_left, nm]
  simp only [H_symm δ Z, B_symm Z]
  simp only [B_add_left, B_smul_left, H_add_left, H_smul_left, B_J_left, H_J_left]
  rw [← CharTwo.add_eq_zero]
  ring_nf
  simp [CharTwo.two_eq_zero, show (4 : k) = 0 by
    calc (4 : k) = 2 + 2 := by ring
         _ = 0 := by simp [CharTwo.two_eq_zero]]

theorem rotate_into (δ : k) (D Z : V k) :
    ∃ a b : k, (a ≠ 0 ∨ b ≠ 0) ∧ B D (a • Z + b • J δ Z) = 0 := by
  by_cases h : B D Z = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by simpa using h⟩
  · refine ⟨B D (J δ Z), B D Z, Or.inr h, ?_⟩
    rw [B_add_right, B_smul_right, B_smul_right]
    rw [mul_comm (B D (J δ Z)), CharTwo.add_self_eq_zero]

end Separation
