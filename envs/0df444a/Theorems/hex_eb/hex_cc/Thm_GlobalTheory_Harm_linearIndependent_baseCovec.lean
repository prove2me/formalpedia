-- Prove2me | Theorems.hex_eb.hex_cc.Thm_GlobalTheory_Harm_linearIndependent_baseCovec
-- name    : GlobalTheory.Harm.linearIndependent_baseCovec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T19:32:05.545809+00:00
-- url     : https://prove2.me/theorems/ebccd092-0b1e-4cfd-9d8d-ecbf5a9dff9b
-- title:
--   Harm: linear Independent base Covec
-- statement:
--   The Harm construction uses the linear Independent base Covec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L451-L454
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L451-L454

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

theorem GlobalTheory.Harm.linearIndependent_baseCovec (h : p + q ≤ n) : LinearIndependent R (baseCovec R h) := by sorry
