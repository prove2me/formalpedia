-- Prove2me | Theorems.hex_f7.hex_31.Thm_GlobalTheory_HTW_mul_small_le_bHat
-- name    : GlobalTheory.HTW.mul_small_le_bHat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:55:02.125005+00:00
-- url     : https://prove2.me/theorems/f7313795-b7eb-579e-83c3-070b0ac08275
-- title:
--   HTW: mul small le b Hat
-- statement:
--   The HTW construction uses the mul small le b Hat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MulSmallBoundsLeRoundedSizeBound.lean#L12-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MulSmallBoundsLeRoundedSizeBound.lean#L12-L36

import Mathlib
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_90.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParametersRoundedSizeBoundWindowStatement
import Definitions.hex_1d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MaxNonThickSizeShiftedValueAndBoundsStatement
import Definitions.hex_0d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MulSmallBoundsLeRoundedSizeBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.HTW

theorem GlobalTheory.HTW.mul_small_le_bHat {D : D7} (L : SizeData₂ D) (C C' : ℝ) (j : ℕ) (hR : Roomy L C') (hC : 0 ≤ C)
    (hCC : 2 * C ≤ C') (hj : 2 * j + 2 ≤ D.host.Lw) :
    C * ((j : ℝ) + 1) * (((wHat D + sHat L + etaHat L : ℕ) : ℝ) + 1) ≤ (bHat L : ℝ) := by sorry
