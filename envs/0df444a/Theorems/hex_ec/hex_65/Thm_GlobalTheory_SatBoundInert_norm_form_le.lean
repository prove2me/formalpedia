-- Prove2me | Theorems.hex_ec.hex_65.Thm_GlobalTheory_SatBoundInert_norm_form_le
-- name    : GlobalTheory.SatBoundInert.norm_form_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:49:46.31557+00:00
-- url     : https://prove2.me/theorems/ec65bcb5-6be4-518c-bc07-3031bd4c6d6a
-- title:
--   Sat Bound Inert: norm form le
-- statement:
--   The Sat Bound Inert construction uses the norm form le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SatakeTrivialBoundInertPlaceUnitarisableSpherica.lean#L12-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SatakeTrivialBoundInertPlaceUnitarisableSpherica.lean#L12-L40

import Mathlib
import Definitions.hex_d3.hex_cd.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TrivialParameterBound
import Definitions.hex_f9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnramifiedDoublingIntegralInertPlace
import Definitions.hex_51.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeTrivialBoundOfBoundedZonalSphericalUnitaryStatement
import Definitions.hex_50.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SatakeTrivialBoundInertPlaceUnitarisableSpherica
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SatBoundInert
open Formalism.UG GlobalTheory.PRep GlobalTheory.LGrp GlobalTheory.LFun

theorem GlobalTheory.SatBoundInert.norm_form_le {V : Type} [AddCommGroup V] [Module ℂ V] (B : V →ₗ[ℂ] V →ₛₗ[starRingEnd ℂ] ℂ)
    (hsym : ∀ v w, B w v = starRingEnd ℂ (B v w)) (hpos : ∀ v, v ≠ 0 → 0 < (B v v).re) (u v : V)
    (h : B u u = B v v) : ‖B u v‖ ≤ (B v v).re := by sorry
