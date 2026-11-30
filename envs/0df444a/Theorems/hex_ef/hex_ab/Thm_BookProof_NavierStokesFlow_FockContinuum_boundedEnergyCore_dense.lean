-- Prove2me | Theorems.hex_ef.hex_ab.Thm_BookProof_NavierStokesFlow_FockContinuum_boundedEnergyCore_dense
-- name    : BookProof.NavierStokesFlow.FockContinuum.boundedEnergyCore_dense
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T07:10:21.644305+00:00
-- url     : https://prove2.me/theorems/efabf18a-7be4-4ced-bbab-dfdfc9ec2ee6
-- title:
--   `BookProof.NavierStokesFlow.FockContinuum.boundedEnergyCore_dense` (μ : Measure X) {g : X → ℝ} (hg : Measurable g) : Dense ((boundedEnergyCore μ g : Submodule ℂ (Lp ℂ 2 μ)) : Set (
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNavierStokesFockContinuum`.
--
--   `BookProof.NavierStokesFlow.FockContinuum.boundedEnergyCore_dense` (μ : Measure X) {g : X → ℝ} (hg : Measurable g) : Dense ((boundedEnergyCore μ g : Submodule ℂ (Lp ℂ 2 μ)) : Set (Lp ℂ 2 μ))
--
--   Formalization note: Lean 4 identifier `BookProof.NavierStokesFlow.FockContinuum.boundedEnergyCore_dense`.

-- Generated from ChapterNavierStokesFockContinuum.lean — theorem BookProof.NavierStokesFlow.FockContinuum.boundedEnergyCore_dense
import Mathlib
import Definitions.hex_89.hex_2a.Def_ChapterNavierStokesFockContinuum
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.FockContinuum


open MeasureTheory



open FullEsa

variable {X : Type*} [MeasurableSpace X]

theorem BookProof.NavierStokesFlow.FockContinuum.boundedEnergyCore_dense (μ : Measure X) {g : X → ℝ} (hg : Measurable g) :
    Dense ((boundedEnergyCore μ g : Submodule ℂ (Lp ℂ 2 μ)) : Set (Lp ℂ 2 μ)) := by sorry
