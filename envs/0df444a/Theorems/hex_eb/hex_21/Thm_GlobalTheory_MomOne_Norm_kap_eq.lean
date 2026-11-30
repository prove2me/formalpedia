-- Prove2me | Theorems.hex_eb.hex_21.Thm_GlobalTheory_MomOne_Norm_kap_eq
-- name    : GlobalTheory.MomOne.Norm.kap_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:53:28.595183+00:00
-- url     : https://prove2.me/theorems/eb21421f-f6be-5c3d-8934-fbcb84680115
-- title:
--   Norm: kap eq
-- statement:
--   The Norm construction uses the kap eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsNormalisedMultiplicativeChart.lean#L92-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsNormalisedMultiplicativeChart.lean#L92-L108

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_8f.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MultiplicativeCoordAddAndComplexMulStatement
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallPointMultiplicativeCoordinateExistsUniqueStatement
import Definitions.hex_0a.hex_03.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesMultiplicativeShiftCompAndSubstStatement
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Definitions.hex_46.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpBinomialPowerSubOneSeriesIntegralityCompositio
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime
import Definitions.hex_07.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormalisedMultiplicativeChart
import Theorems.hex_b7.hex_92.Thm_Formalism_BasicNotions_RowSide_RowLatticeBoundForBasis_kap_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.Norm
variable {q : ℕ} [hq : Fact q.Prime]

theorem GlobalTheory.MomOne.Norm.kap_eq {d : ℕ} (hd : 0 < d) (n : ℕ) (u b : ℤ) :
    kap1 d 1 (((u : ℂ) + (b : ℂ) * wK d) / (q : ℂ) ^ n) = rt q n ^ b := by sorry
