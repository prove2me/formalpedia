-- Prove2me | Theorems.hex_e7.hex_28.Thm_BookProof_NavierStokesFlow_FockOfFock_hTwoLevel_isSymmetricDom
-- name    : BookProof.NavierStokesFlow.FockOfFock.hTwoLevel_isSymmetricDom
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-11T17:07:35.511986+00:00
-- url     : https://prove2.me/theorems/e728788a-86a8-4b93-a17c-5494c47dc063
-- title:
--   `BookProof.NavierStokesFlow.FockOfFock.hTwoLevel_isSymmetricDom` (ext : J → ℝ) (eps : K → ℝ) : IsSymmetricDom (hTwoLevel ext eps)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNavierStokesFockEsa`.
--
--   `BookProof.NavierStokesFlow.FockOfFock.hTwoLevel_isSymmetricDom` (ext : J → ℝ) (eps : K → ℝ) : IsSymmetricDom (hTwoLevel ext eps)
--
--   Formalization note: Lean 4 identifier `BookProof.NavierStokesFlow.FockOfFock.hTwoLevel_isSymmetricDom`.

-- Generated from ChapterNavierStokesFockEsa.lean — theorem BookProof.NavierStokesFlow.FockOfFock.hTwoLevel_isSymmetricDom
import Mathlib
import Definitions.hex_b9.hex_03.Def_ChapterNavierStokesFockEsa
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_1a.hex_66.Def_ChapterNavierStokesFockSpace
import Definitions.hex_dd.hex_cc.Def_ChapterNavierStokesFullEsa
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
open BookProof.FockSecondQuantization
open BookProof.NavierStokesFlow.FockOfFock
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.FullEsa.NSFullData
open BookProof.NavierStokesFlow


open MeasureTheory



open FullEsa LagrangianEsa

variable {M : Type*} [DecidableEq M]
variable {M : Type*} [DecidableEq M] {Ω : Type*} [MeasurableSpace Ω]
variable {J K : Type*} [DecidableEq J] [DecidableEq K]

omit [DecidableEq J] [DecidableEq K] in

theorem BookProof.NavierStokesFlow.FockOfFock.hTwoLevel_isSymmetricDom (ext : J → ℝ) (eps : K → ℝ) :
    IsSymmetricDom (hTwoLevel ext eps) := by sorry
