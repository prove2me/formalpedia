-- Prove2me | Theorems.hex_dd.hex_7c.Thm_GroundTheory_PAdicHodge_WABridge_rep_eq
-- name    : GroundTheory.PAdicHodge.WABridge.rep_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T19:04:24.21013+00:00
-- url     : https://prove2.me/theorems/dd7c1488-d9a9-5371-81d6-9603ea69ec61
-- title:
--   WABridge: rep eq
-- statement:
--   The WABridge construction uses the rep eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeGerm.lean#L122-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeGerm.lean#L122-L124

import Mathlib
import Definitions.hex_a4.hex_88.Def_GroundTheory_PAdicHodge_WABridgeCris
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WABridge
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)

theorem GroundTheory.PAdicHodge.WABridge.rep_eq {x : (𝓣).RobbaTilde} (hx : x ∈ allRad p) {ρ : Set.Ioo (0 : ℝ) 1}
    {y : (𝓣).RobbaExt ρ} (h : (𝓣).ofRad ρ y = x) : rep hx ρ = y := by sorry
