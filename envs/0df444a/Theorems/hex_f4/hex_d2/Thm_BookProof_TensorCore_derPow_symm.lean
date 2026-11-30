-- Prove2me | Theorems.hex_f4.hex_d2.Thm_BookProof_TensorCore_derPow_symm
-- name    : BookProof.TensorCore.derPow_symm
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T16:05:34.829002+00:00
-- url     : https://prove2.me/theorems/f4d222cd-809c-4162-9a31-98ae7f06263b
-- title:
--   `BookProof.TensorCore.derPow_symm` (hA : SymmetricOn D₂ A) (n : ℕ) : ∀ x y : ((domSpace Hs D₂).pow n), (inner ℂ (derPow Hs D₂ A n x) (inclPow Hs D₂ n y) : ℂ) = inner ℂ (inclPow Hs
-- statement:
--   Prove the following Lean 4 theorem from `ChapterTensorGraphCore`.
--
--   `BookProof.TensorCore.derPow_symm` (hA : SymmetricOn D₂ A) (n : ℕ) : ∀ x y : ((domSpace Hs D₂).pow n), (inner ℂ (derPow Hs D₂ A n x) (inclPow Hs D₂ n y) : ℂ) = inner ℂ (inclPow Hs D₂ n x) (derPow Hs D₂ A n y)
--
--   Formalization note: Lean 4 identifier `BookProof.TensorCore.derPow_symm`.

-- Generated from ChapterTensorGraphCore.lean — theorem BookProof.TensorCore.derPow_symm
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_4a.hex_2a.Def_ChapterGraphCoreTransfer
import Mathlib
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
open BookProof.TensorCore



open scoped TensorProduct
open BookProof.FarisLavine BookProof.GraphCore

noncomputable section

variable (Hs : IPSpace) (D₂ : Submodule ℂ Hs.carrier)
variable (A : D₂ →ₗ[ℂ] Hs.carrier)
variable (D : Submodule ℂ Hs.carrier)

theorem BookProof.TensorCore.derPow_symm (hA : SymmetricOn D₂ A) (n : ℕ) :
    ∀ x y : ((domSpace Hs D₂).pow n),
      (inner ℂ (derPow Hs D₂ A n x) (inclPow Hs D₂ n y) : ℂ)
        = inner ℂ (inclPow Hs D₂ n x) (derPow Hs D₂ A n y) := by sorry
