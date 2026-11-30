-- Prove2me | Theorems.hex_f9.hex_0f.Thm_GlobalTheory_ClassFin_IdempotentCornerSection_map_blk
-- name    : GlobalTheory.ClassFin.IdempotentCornerSection.map_blk
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T05:43:49.223579+00:00
-- url     : https://prove2.me/theorems/f90fdeb7-d041-40e0-ae84-00dacfc9cd2c
-- title:
--   Idempotent Corner Section: map blk
-- statement:
--   The Idempotent Corner Section construction uses the map blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsPolynomialSectionBlockDiagonalMap.lean#L78-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsPolynomialSectionBlockDiagonalMap.lean#L78-L80

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_b4.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsAutStableSLMatrixGroupImageBlockDiagPartStatement
import Definitions.hex_75.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_BlockDiagPartOfRatIdempotentOneAndMulOfTriangulaStatement
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRatLinearParamBlockDiagKernelStatement
import Definitions.hex_2e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_DescendBlockDiagPartRatPolyOfFibreConstStatement
import Definitions.hex_e9.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsPolynomialSectionBlockDiagonalMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin GlobalTheory.ClassFin.IdempotentCornerSection
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (φ : R →ₐ[ℚ] S)

theorem GlobalTheory.ClassFin.IdempotentCornerSection.map_blk (e : Matrix ι ι ℚ) (g : Matrix ι ι R) :
    φ.mapMatrix (blk e g) = blk e (φ.mapMatrix g) := by sorry
