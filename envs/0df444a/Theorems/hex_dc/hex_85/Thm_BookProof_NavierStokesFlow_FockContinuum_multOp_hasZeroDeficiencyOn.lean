-- Prove2me | Theorems.hex_dc.hex_85.Thm_BookProof_NavierStokesFlow_FockContinuum_multOp_hasZeroDeficiencyOn
-- name    : BookProof.NavierStokesFlow.FockContinuum.multOp_hasZeroDeficiencyOn
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T13:03:52.227733+00:00
-- url     : https://prove2.me/theorems/dc85b525-d85f-461e-9ea9-f17f42b501b5
-- title:
--   `BookProof.NavierStokesFlow.FockContinuum.multOp_hasZeroDeficiencyOn` (μ : Measure X) {g : X → ℝ} (hg : Measurable g) : HasZeroDeficiencyOn (boundedEnergyCore μ g) (multOp μ hg)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNavierStokesFockContinuum`.
--
--   `BookProof.NavierStokesFlow.FockContinuum.multOp_hasZeroDeficiencyOn` (μ : Measure X) {g : X → ℝ} (hg : Measurable g) : HasZeroDeficiencyOn (boundedEnergyCore μ g) (multOp μ hg)
--
--   Formalization note: Lean 4 identifier `BookProof.NavierStokesFlow.FockContinuum.multOp_hasZeroDeficiencyOn`.

-- Generated from ChapterNavierStokesFockContinuum.lean — theorem BookProof.NavierStokesFlow.FockContinuum.multOp_hasZeroDeficiencyOn
import Mathlib
import Definitions.hex_89.hex_2a.Def_ChapterNavierStokesFockContinuum
import Definitions.hex_8c.hex_4d.Def_ChapterLinftyMultiplication
import Definitions.hex_dd.hex_bd.Def_ChapterNavierStokesFlow
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
open BookProof.ChapterLinftyMultiplication
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.FockContinuum


open MeasureTheory



open FullEsa

variable {X : Type*} [MeasurableSpace X]

theorem BookProof.NavierStokesFlow.FockContinuum.multOp_hasZeroDeficiencyOn (μ : Measure X) {g : X → ℝ} (hg : Measurable g) :
    HasZeroDeficiencyOn (boundedEnergyCore μ g) (multOp μ hg) := by sorry
