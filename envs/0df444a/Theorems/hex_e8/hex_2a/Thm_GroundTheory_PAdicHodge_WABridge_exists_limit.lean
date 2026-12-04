-- Prove2me | Theorems.hex_e8.hex_2a.Thm_GroundTheory_PAdicHodge_WABridge_exists_limit
-- name    : GroundTheory.PAdicHodge.WABridge.exists_limit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:22:25.658257+00:00
-- url     : https://prove2.me/theorems/e82ac852-9501-5188-994f-4f3abf31f13f
-- title:
--   WABridge: exists limit
-- statement:
--   The WABridge construction uses the exists limit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeCris.lean#L203-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeCris.lean#L203-L220

import Mathlib
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_46.hex_f8.Def_GroundTheory_PAdicHodge_InstMulSemiringActionGalPlus
import Definitions.hex_09.hex_92.Def_GroundTheory_PAdicHodge_BCrisNewtonApprox
import Definitions.hex_a4.hex_88.Def_GroundTheory_PAdicHodge_WABridgeCris
import Theorems.hex_64.hex_dc.Thm_GroundTheory_PAdicHodge_DMTeich_exists_limit
import Theorems.hex_f5.hex_59.Thm_GroundTheory_PAdicHodge_WittLift_exists_limit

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
open _root_.WittVector WittTilt WAEval TeichLift ACris PhiGamma IsPerfectoidField
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "θ" => fontaineTheta (normInteger ℂ_[p]) p
set_option maxHeartbeats 1000000

theorem GroundTheory.PAdicHodge.WABridge.exists_limit (t : ℕ → ACrisZero ℂ_[p] p)
    (ht : ∀ N N', N ≤ N' → ∃ d : ACrisZero ℂ_[p] p, t N - t N' = (p : ACrisZero ℂ_[p] p) ^ N * d) :
    ∃ c : ACris ℂ_[p] p, ∀ N, ∃ d : ACris ℂ_[p] p,
      c - algebraMap _ (ACris ℂ_[p] p) (t N) = (p : ACris ℂ_[p] p) ^ N * d := by sorry
