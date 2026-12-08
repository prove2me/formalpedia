-- Prove2me | Theorems.hex_fa.hex_fa.Thm_GlobalTheory_FlagFibre_measurePreserving_mul_uni
-- name    : GlobalTheory.FlagFibre.measurePreserving_mul_uni
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T02:17:25.756673+00:00
-- url     : https://prove2.me/theorems/fafa6215-9e0b-5f75-bdef-ca7af105826c
-- title:
--   Flag Fibre: measure Preserving mul uni
-- statement:
--   The Flag Fibre construction uses the measure Preserving mul uni property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MeasurePreservingGlueLowerUnitriangularBlocks.lean#L37-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MeasurePreservingGlueLowerUnitriangularBlocks.lean#L37-L46

import Mathlib
import Definitions.hex_c4.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBlockOrderedSumEquivTrueIndex
import Definitions.hex_ab.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VecOfMulToMatMul
import Definitions.hex_df.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurePreservingGlueLowerUnitriangularBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField MeasureTheory Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.HodgeDomain GlobalTheory.TrueCx GlobalTheory.FlagFibre
open scoped ComplexOrder ENNReal
open GlobalTheory GlobalTheory.FlagFibre
variable {r p q : ℕ}

theorem GlobalTheory.FlagFibre.measurePreserving_mul_uni (y : Low q → ℂ) :
    MeasurePreserving (fun v : Fin p × Fin q → ℂ => vecOf (toMat v * uni y)) volume volume := by sorry
