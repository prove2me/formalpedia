-- Prove2me | Theorems.hex_f6.hex_e2.Thm_GlobalTheory_HWL_SeriesEval_ev_div
-- name    : GlobalTheory.HWL.SeriesEval.ev_div
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:36:43.610746+00:00
-- url     : https://prove2.me/theorems/f6e27c66-c905-5cc9-b66f-598b7e0ee6f3
-- title:
--   Series Eval: ev div
-- statement:
--   The Series Eval construction uses the ev div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniqueEv.lean#L61-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniqueEv.lean#L61-L73

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_c2.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueFixedPointOfAdicContraction
import Definitions.hex_49.hex_d2.Def_ReciprocityTheory_AdicCompleteness_IsAdicCompleteComapConstantCoeff
import Definitions.hex_7b.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueEv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.SeriesEval
open PowerSeries IsLocalRing Filter Topology
variable {O : Type*} [CommRing O] [IsLocalRing O]
variable [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O]
variable {L : Type*} [CommRing L] [Algebra O L]

theorem GlobalTheory.HWL.SeriesEval.ev_div {c : O} (hc : c ∈ maximalIdeal O) (x : L⟦X⟧)
    (hx : constantCoeff x = algebraMap O L c) :
    ∃ z : L⟦X⟧, ∀ b : O⟦X⟧, ∃ (r : O) (q : O⟦X⟧), ∀ ev : O⟦X⟧ →ₐ[O] L⟦X⟧, ev X = x →
      ev b = C (algebraMap O L r) + X * (z * ev q) := by sorry
