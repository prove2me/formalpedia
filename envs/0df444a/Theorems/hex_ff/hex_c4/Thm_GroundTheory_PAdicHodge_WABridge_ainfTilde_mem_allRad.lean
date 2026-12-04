-- Prove2me | Theorems.hex_ff.hex_c4.Thm_GroundTheory_PAdicHodge_WABridge_ainfTilde_mem_allRad
-- name    : GroundTheory.PAdicHodge.WABridge.ainfTilde_mem_allRad
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:52:02.069537+00:00
-- url     : https://prove2.me/theorems/ffc4809e-4f4f-587f-8b57-402b70575e63
-- title:
--   WABridge: ainf Tilde mem all Rad
-- statement:
--   The WABridge construction uses the ainf Tilde mem all Rad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeGerm.lean#L75-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeGerm.lean#L75-L76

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

theorem GroundTheory.PAdicHodge.WABridge.ainfTilde_mem_allRad (a : AInf ℂ_[p] p) : ainfTilde p a ∈ allRad p := by sorry
