-- Prove2me | Theorems.hex_ff.hex_c1.Thm_GlobalTheory_MomOne_ChordLaw_psubst_psubst
-- name    : GlobalTheory.MomOne.ChordLaw.psubst_psubst
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:20:39.608744+00:00
-- url     : https://prove2.me/theorems/ffc1d3ff-730e-5ac0-9ece-6433fb3974c6
-- title:
--   Chord Law: psubst psubst
-- statement:
--   The Chord Law construction uses the psubst psubst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsFormalGroupAdd.lean#L299-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsFormalGroupAdd.lean#L299-L303

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_22.hex_f3.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_NodalSeriesPeriods
import Definitions.hex_1a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NatCastMulCoeffOfPderivEq
import Definitions.hex_c2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFormalGroupAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.ChordLaw
open MvPowerSeries
variable {k : Type} [CommRing k] {σ τ : Type}

theorem GlobalTheory.MomOne.ChordLaw.psubst_psubst {g : MvPowerSeries σ k} (hg : constantCoeff g = 0) {a : PowerSeries k}
    (ha : PowerSeries.constantCoeff a = 0) (f : PowerSeries k) :
    PowerSeries.subst g (PowerSeries.subst a f) = PowerSeries.subst (PowerSeries.subst g a) f := by sorry
