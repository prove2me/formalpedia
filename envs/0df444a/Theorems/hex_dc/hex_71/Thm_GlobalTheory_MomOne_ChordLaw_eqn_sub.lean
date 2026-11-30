-- Prove2me | Theorems.hex_dc.hex_71.Thm_GlobalTheory_MomOne_ChordLaw_eqn_sub
-- name    : GlobalTheory.MomOne.ChordLaw.eqn_sub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:22:17.802813+00:00
-- url     : https://prove2.me/theorems/dc7176ba-ecf8-4145-8f35-0b92381e1260
-- title:
--   Chord Law: eqn sub
-- statement:
--   The Chord Law construction uses the eqn sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsFormalGroupAdd.lean#L158-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsFormalGroupAdd.lean#L158-L164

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
variable {R : Type} [CommRing R] {σ : Type}

theorem GlobalTheory.MomOne.ChordLaw.eqn_sub {A : Type} [CommRing A] {W : WeierstrassCurve A} {u₀ w₀ u₁ w₁ : A}
    (h₀ : eqn W u₀ w₀ = 0) (h₁ : eqn W u₁ w₁ = 0) :
    (1 - W.a₁ * u₁ - W.a₂ * u₁ ^ 2 - W.a₃ * (w₀ + w₁) - W.a₄ * u₁ * (w₀ + w₁)
      - W.a₆ * (w₀ ^ 2 + w₀ * w₁ + w₁ ^ 2)) * (w₀ - w₁) =
    (u₀ ^ 2 + u₀ * u₁ + u₁ ^ 2 + W.a₁ * w₀ + W.a₂ * (u₀ + u₁) * w₀ + W.a₄ * w₀ ^ 2) * (u₀ - u₁) := by sorry
