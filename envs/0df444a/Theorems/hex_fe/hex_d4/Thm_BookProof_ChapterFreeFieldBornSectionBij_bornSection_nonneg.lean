-- Prove2me | Theorems.hex_fe.hex_d4.Thm_BookProof_ChapterFreeFieldBornSectionBij_bornSection_nonneg
-- name    : BookProof.ChapterFreeFieldBornSectionBij.bornSection_nonneg
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-05T06:57:32.484816+00:00
-- url     : https://prove2.me/theorems/fed4353c-b35f-4224-84ab-5be9146a24da
-- title:
--   `BookProof.ChapterFreeFieldBornSectionBij.bornSection_nonneg` (p : Fin n → ℝ) : bornSection p ∈ nonnegOrthant n
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFreeFieldBornSectionBij`.
--
--   `BookProof.ChapterFreeFieldBornSectionBij.bornSection_nonneg` (p : Fin n → ℝ) : bornSection p ∈ nonnegOrthant n
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterFreeFieldBornSectionBij.bornSection_nonneg`.

-- Generated from ChapterFreeFieldBornSectionBij.lean — theorem BookProof.ChapterFreeFieldBornSectionBij.bornSection_nonneg
import Definitions.hex_01.hex_12.Def_ChapterFreeFieldGaussian
import Definitions.hex_47.hex_a0.Def_ChapterFreeFieldSphere
import Definitions.hex_b4.hex_4e.Def_ChapterFreeFieldSphereSupport
import Definitions.hex_b6.hex_03.Def_ChapterFreeFieldBorn
import Definitions.hex_0f.hex_4e.Def_ChapterFreeFieldBornSurj
import Mathlib
import Definitions.hex_58.hex_e2.Def_ChapterFreeFieldBornSectionBij
open BookProof.ChapterFreeFieldBornSectionBij

variable {n : ℕ}


open MeasureTheory
open BookProof.ChapterFreeFieldGaussian BookProof.ChapterFreeFieldSphere
open BookProof.ChapterFreeFieldSphereSupport BookProof.ChapterFreeFieldBorn
open BookProof.ChapterFreeFieldBornSurj

theorem BookProof.ChapterFreeFieldBornSectionBij.bornSection_nonneg (p : Fin n → ℝ) : bornSection p ∈ nonnegOrthant n := by sorry
