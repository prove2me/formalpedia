-- Prove2me | Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
-- name    : GlobalTheory.Harm.IsPerp.act
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T19:29:58.078901+00:00
-- url     : https://prove2.me/theorems/ef17db48-971e-4280-bc5c-779aefa5bc14
-- title:
--   Is Perp: act
-- statement:
--   The Is Perp construction uses the act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L376-L379
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L376-L379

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
variable [Fintype κ] [DecidableEq κ]

theorem GlobalTheory.Harm.IsPerp.act {ε : T → Fin p → κ → R} {φ : T → Fin q → κ → R} (h : IsPerp ε φ)
    (g : T → GL κ R) :
    IsPerp (fun t a => covecAct (g t) (ε t a)) (fun t b => vecAct (g t) (φ t b)) := by sorry
