-- Prove2me | Theorems.hex_fe.hex_58.Thm_GlobalTheory_Harm_minorProd_isHomogeneous
-- name    : GlobalTheory.Harm.minorProd_isHomogeneous
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T21:01:37.540675+00:00
-- url     : https://prove2.me/theorems/fe58604b-7a0b-46a5-a4e4-ba200266cdb2
-- title:
--   Harm: minor Prod is Homogeneous
-- statement:
--   The Harm construction uses the minor Prod is Homogeneous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L254-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L254-L259

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R S : Type*} [CommRing R] [CommRing S] {T : Type*} {p q n : ℕ} {κ κ' κ'' : Type*}
variable [Fintype κ] {M : Type*} [AddCommMonoid M]

theorem GlobalTheory.Harm.minorProd_isHomogeneous [Fintype T] (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ)
    (ε : T → Fin p → κ → R) (φ : T → Fin q → κ → R) :
    (minorProd c c' ε φ).IsHomogeneous (typeDegree c c') := by sorry
