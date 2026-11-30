-- Prove2me | Theorems.hex_eb.hex_19.Thm_GlobalTheory_Harm_eval_yForm
-- name    : GlobalTheory.Harm.eval_yForm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T19:32:11.112279+00:00
-- url     : https://prove2.me/theorems/eb19db03-544e-461d-b13e-f867131a4c5a
-- title:
--   Harm: eval y Form
-- statement:
--   The Harm construction uses the eval y Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L98-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L98-L100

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
variable [Fintype κ]

theorem GlobalTheory.Harm.eval_yForm (z : Var T p q κ → R) (t : T) (b : Fin q) (φ : κ → R) :
    eval z (yForm t b φ) = φ ⬝ᵥ fun k => z (yVar t b k) := by sorry
