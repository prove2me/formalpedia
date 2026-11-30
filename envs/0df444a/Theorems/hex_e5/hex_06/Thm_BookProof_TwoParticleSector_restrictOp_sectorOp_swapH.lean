-- Prove2me | Theorems.hex_e5.hex_06.Thm_BookProof_TwoParticleSector_restrictOp_sectorOp_swapH
-- name    : BookProof.TwoParticleSector.restrictOp_sectorOp_swapH
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-09T17:25:30.93421+00:00
-- url     : https://prove2.me/theorems/e506860f-1b97-4111-8a14-02b95c0f1903
-- title:
--   `BookProof.TwoParticleSector.restrictOp_sectorOp_swapH` (x : sectorCore Hs D₂ D 2) : restrictOp (sectorOp Hs D₂ A 2) (sectorCore_le_sectorDom Hs D₂ D 2) ⟨swapH Hs (x : (Hs.pow 2).c
-- statement:
--   Prove the following Lean 4 theorem from `ChapterTwoParticleSectorEsa`.
--
--   `BookProof.TwoParticleSector.restrictOp_sectorOp_swapH` (x : sectorCore Hs D₂ D 2) : restrictOp (sectorOp Hs D₂ A 2) (sectorCore_le_sectorDom Hs D₂ D 2) ⟨swapH Hs (x : (Hs.pow 2).carrier), swapH_mem_sectorCore Hs D₂ D x.2⟩ = swapH Hs (restrictOp (sectorOp Hs D₂ A 2) (sectorCore_le_sectorDom Hs D₂ D 2) x)
--
--   Formalization note: Lean 4 identifier `BookProof.TwoParticleSector.restrictOp_sectorOp_swapH`.

-- Generated from ChapterTwoParticleSectorEsa.lean — theorem BookProof.TwoParticleSector.restrictOp_sectorOp_swapH
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_48.hex_d2.Def_ChapterReducingSubspaceEsa
import Mathlib
import Definitions.hex_23.hex_5f.Def_ChapterTwoParticleSectorEsa
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_4a.hex_2a.Def_ChapterGraphCoreTransfer
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
import Theorems.hex_69.hex_1b.Thm_BookProof_TensorCore_sectorCore_le_sectorDom
import Definitions.hex_e7.hex_ed.Def_ChapterBddBelowFiberSumEsa
import Definitions.hex_8c.hex_90.Def_ChapterGroupAverageEsa
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Theorems.hex_8a.hex_53.Thm_BookProof_TwoParticleSector_swapH_mem_sectorCore
open BookProof.DirectSumEsa
open BookProof.GraphCore
open BookProof.TensorCore
open BookProof.TwoParticleSector



open scoped TensorProduct
open BookProof.FarisLavine BookProof.GraphCore BookProof.ReducedEsa BookProof.TensorCore

noncomputable section

variable (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
variable {X}
variable (Hs : IPSpace) (D₂ : Submodule ℂ Hs.carrier)
variable (A : D₂ →ₗ[ℂ] Hs.carrier)
variable (D : Submodule ℂ Hs.carrier)

theorem BookProof.TwoParticleSector.restrictOp_sectorOp_swapH (x : sectorCore Hs D₂ D 2) :
    restrictOp (sectorOp Hs D₂ A 2) (sectorCore_le_sectorDom Hs D₂ D 2)
        ⟨swapH Hs (x : (Hs.pow 2).carrier), swapH_mem_sectorCore Hs D₂ D x.2⟩
      = swapH Hs (restrictOp (sectorOp Hs D₂ A 2) (sectorCore_le_sectorDom Hs D₂ D 2) x) := by sorry
