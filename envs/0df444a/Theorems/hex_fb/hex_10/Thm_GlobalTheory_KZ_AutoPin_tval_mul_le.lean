-- Prove2me | Theorems.hex_fb.hex_10.Thm_GlobalTheory_KZ_AutoPin_tval_mul_le
-- name    : GlobalTheory.KZ.AutoPin.tval_mul_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T17:10:19.842455+00:00
-- url     : https://prove2.me/theorems/fb10e2d4-92e3-5a47-bc71-0020b68a149d
-- title:
--   Auto Pin: tval mul le
-- statement:
--   The Auto Pin construction uses the tval mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowerSeriesEqOfCongruentValuesAtPrimitiveRoots.lean#L56-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowerSeriesEqOfCongruentValuesAtPrimitiveRoots.lean#L56-L73

import Mathlib
import Definitions.hex_d6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotZeroChi
import Definitions.hex_b7.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoefficientCongruenceOfTwistedValues
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SeriesEqZeroOfValsTendstoZero
import Definitions.hex_be.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CoefSup
import Definitions.hex_83.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralIffNormLeOne
import Definitions.hex_b3.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowerSeriesEqOfCongruentValuesAtPrimitiveRoots
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.Ord2 UpperTheory.V.HV Formalism.ConjugateSelfDual PowerSeries
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.AutoPin

theorem GlobalTheory.KZ.AutoPin.tval_mul_le (l : ℕ) [Fact l.Prime] (P Q : PowerSeries (Qbar l)) (N : ℕ) (z : Qbar l) (hP : ∀ n, ‖P.coeff n‖ ≤ 1)
    (hQ : ∀ n, ‖Q.coeff n‖ ≤ 1) (hz : ‖z - 1‖ ≤ 1) :
    ‖tval (P * Q) N z - tval P N z * tval Q N z‖ ≤ ‖(z - 1) ^ N‖ := by sorry
