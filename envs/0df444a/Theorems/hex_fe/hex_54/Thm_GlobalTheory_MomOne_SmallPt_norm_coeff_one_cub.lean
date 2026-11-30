-- Prove2me | Theorems.hex_fe.hex_54.Thm_GlobalTheory_MomOne_SmallPt_norm_coeff_one_cub
-- name    : GlobalTheory.MomOne.SmallPt.norm_coeff_one_cub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:55:52.96056+00:00
-- url     : https://prove2.me/theorems/fe5410ae-946d-4d01-aca1-78b37b81adda
-- title:
--   Small Pt: norm coeff one cub
-- statement:
--   The Small Pt construction uses the norm coeff one cub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SmallPointMultiplicativeCoordinateExistsUnique.lean#L168-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SmallPointMultiplicativeCoordinateExistsUnique.lean#L168-L181

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RingHomPointBijective
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_17.hex_82.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallPointMultiplicativeCoordinateExistsUnique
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
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.SmallPt
variable {q : ℕ} [Fact q.Prime]
variable {M : Mdl q}

theorem GlobalTheory.MomOne.SmallPt.norm_coeff_one_cub (h : M.Ok) {u : ℂ_[q]} (hu : ‖u‖ < 1) : ‖coeff 1 (cub M.W u)‖ = 1 := by sorry
