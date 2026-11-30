-- Prove2me | Theorems.hex_ec.hex_1d.Thm_BookProof_DirectSumEsa_fockH_isSymmetricDom
-- name    : BookProof.DirectSumEsa.fockH_isSymmetricDom
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-27T05:19:03.187874+00:00
-- url     : https://prove2.me/theorems/ec1dcb4b-614b-4d68-a4c0-7fbfbcad89dd
-- title:
--   `BookProof.DirectSumEsa.fockH_isSymmetricDom` {w : ℝ → ℝ} (hw : Measurable w) : FullEsa.IsSymmetricDom (fockH hw)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterDirectSumEsa`.
--
--   `BookProof.DirectSumEsa.fockH_isSymmetricDom` {w : ℝ → ℝ} (hw : Measurable w) : FullEsa.IsSymmetricDom (fockH hw)
--
--   Formalization note: Lean 4 identifier `BookProof.DirectSumEsa.fockH_isSymmetricDom`.

-- Generated from ChapterDirectSumEsa.lean — theorem BookProof.DirectSumEsa.fockH_isSymmetricDom
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Mathlib
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_8c.hex_4d.Def_ChapterLinftyMultiplication
import Definitions.hex_89.hex_2a.Def_ChapterNavierStokesFockContinuum
import Definitions.hex_dd.hex_cc.Def_ChapterNavierStokesFullEsa
import Theorems.hex_19.hex_27.Thm_BookProof_NavierStokesFlow_FullEsa_IsSymmetricDom_sub
import Definitions.hex_fe.hex_56.Def_ChapterAbelianGelfandModel
import Definitions.hex_e7.hex_ed.Def_ChapterBddBelowFiberSumEsa
open BookProof.ChapterLinftyMultiplication
open BookProof.NavierStokesFlow.FockContinuum
open BookProof.NavierStokesFlow.FullEsa
open BookProof.NavierStokesFlow.FullEsa.NSFullData
open BookProof.DirectSumEsa


open scoped ENNReal


open BookProof.FarisLavine

noncomputable section

variable {ι : Type*} {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
  [∀ i, InnerProductSpace ℂ (G i)]

variable {D : ∀ i, Submodule ℂ (G i)}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem BookProof.DirectSumEsa.fockH_isSymmetricDom {w : ℝ → ℝ} (hw : Measurable w) :
    IsSymmetricDom (fockH hw) := by sorry
