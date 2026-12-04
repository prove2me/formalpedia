-- Prove2me | Theorems.hex_e8.hex_3d.Thm_GroundTheory_PAdicHodge_WABridge_mem_range_ofRad_of_le
-- name    : GroundTheory.PAdicHodge.WABridge.mem_range_ofRad_of_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T18:50:37.540577+00:00
-- url     : https://prove2.me/theorems/e83d22f3-1e22-52cb-95a0-1be7eacfe513
-- title:
--   WABridge: mem range of Rad of le
-- statement:
--   The WABridge construction uses the mem range of Rad of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeGerm.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeGerm.lean#L26-L29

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

theorem GroundTheory.PAdicHodge.WABridge.mem_range_ofRad_of_le {ρ ρ' : Set.Ioo (0 : ℝ) 1} (h : (ρ' : ℝ) ≤ ρ) {x : (𝓣).RobbaTilde}
    (hx : x ∈ ((𝓣).ofRad ρ).range) : x ∈ ((𝓣).ofRad ρ').range := by sorry
