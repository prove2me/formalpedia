-- Prove2me | Theorems.hex_e6.hex_a1.Thm_GroundTheory_PAdicHodge_WABridge_exists_pow_mul_eq
-- name    : GroundTheory.PAdicHodge.WABridge.exists_pow_mul_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:16:05.312585+00:00
-- url     : https://prove2.me/theorems/e6a109d8-b2dc-59c3-bfea-4a26db200f18
-- title:
--   WABridge: exists pow mul eq
-- statement:
--   The WABridge construction uses the exists pow mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridge.lean#L75-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridge.lean#L75-L84

import Mathlib
import Definitions.hex_90.hex_69.Def_GroundTheory_PAdicHodge_WABridgeApprox
import Definitions.hex_bf.hex_02.Def_GroundTheory_PAdicHodge_WABridge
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
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma Laurent ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p

theorem GroundTheory.PAdicHodge.WABridge.exists_pow_mul_eq {z : 𝔸} {j N : ℕ} (hz : gn ℂ_[p] p (radA p) z ≤ radA p ^ N) :
    ∃ d ∈ ACrisZero ℂ_[p] p, (p : 𝔸) ^ j * z = (p : 𝔸) ^ N * d := by sorry
