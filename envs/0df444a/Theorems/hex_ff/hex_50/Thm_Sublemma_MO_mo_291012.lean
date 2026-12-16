-- Prove2me | Theorems.hex_ff.hex_50.Thm_Sublemma_MO_mo_291012
-- name    : Sublemma.MO.mo_291012
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:15:39.191808+00:00
-- url     : https://prove2.me/theorems/ff50a2b3-30d5-5b69-a667-30c8ed0f1f94
-- title:
--   Two-colorings of a two-by-three grid up to row and column permutations
-- statement:
--   There are $13$ ways to color a $2\times3$ grid with two labeled colors up to independent permutations of rows and columns. The cycle-index expression
--
--   $$
--   \frac{2^6}{12}+\frac{2^4}{4}+\frac{2^3}{3}+\frac{2^2}{6}+\frac{2}{6}
--   $$
--
--   also equals $13$.
-- source:
--   https://mathoverflow.net/questions/291012

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_291012 :
  let gridSetoid (n m k : ℕ) : Setoid (Fin n → Fin m → Fin k) := {
    r := fun f g => ∃ (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)), ∀ i j, g (σ i) (τ j) = f i j
    iseqv :=
      { refl := fun f => ⟨1, 1, fun _ _ => rfl⟩
        symm := by
          rintro f g ⟨σ, τ, h⟩
          exact ⟨σ⁻¹, τ⁻¹, fun i j => by simpa using (h (σ⁻¹ i) (τ⁻¹ j)).symm⟩
        trans := by
          rintro f g h ⟨σ, τ, h1⟩ ⟨σ', τ', h2⟩
          exact ⟨σ.trans σ', τ.trans τ', fun i j => by simp [h2, h1]⟩ } }
  Nat.card (Quotient (gridSetoid 2 3 2)) = 13 ∧
    ((1 : ℚ) / 12 * 2 ^ 6 + 1 / 4 * 2 ^ 4 + 1 / 3 * 2 ^ 3 + 1 / 6 * 2 ^ 2 + 1 / 6 * 2 = 13) := by sorry
end Sublemma.MO
