-- Prove2me | Theorems.hex_ef.hex_13.Thm_GlobalTheory_LevelFormsReal_integral_im_eq_zero
-- name    : GlobalTheory.LevelFormsReal.integral_im_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:47:34.839588+00:00
-- url     : https://prove2.me/theorems/ef1391d0-c8ed-5a46-b96c-7a0075c0ac3d
-- title:
--   Level Forms Real: integral im eq zero
-- statement:
--   The Level Forms Real construction uses the integral im eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/LevelZeroFormDiagonalBigCellImEqZero.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/LevelZeroFormDiagonalBigCellImEqZero.lean#L24-L30

import Mathlib
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_ed.hex_80.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelModuleFormEqIntegralOfCompactCoeffStatement
import Definitions.hex_30.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TopDensityBigCellEqProdLevelWeightsMulTopFormStatement
import Definitions.hex_3c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelZeroFormDiagonalBigCellImEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Filter Topology MeasureTheory
open GlobalTheory GlobalTheory.LevelFormsReal

theorem GlobalTheory.LevelFormsReal.integral_im_eq_zero {f : ℂ → ℂ} (hf : ∀ t, t ≠ 0 → (f t).im = 0) :
    (∫ t : ℂ, f t).im = 0 := by sorry
