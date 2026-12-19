-- Prove2me | Theorems.hex_ec.hex_a9.Thm_GroundTheory_PAdicHodge_WittTilt_exists_unramifiedToWFrac_rootOfUnity
-- name    : GroundTheory.PAdicHodge.WittTilt.exists_unramifiedToWFrac_rootOfUnity
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T00:01:37.193971+00:00
-- url     : https://prove2.me/theorems/eca97cac-1036-54b9-bf60-1e5f60376444
-- title:
--   Witt Tilt: exists unramified To WFrac root Of Unity
-- statement:
--   The Witt Tilt construction uses the exists unramified To WFrac root Of Unity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WACommonKappa.lean#L228-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WACommonKappa.lean#L228-L236

import Mathlib
import Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon
import Definitions.hex_d5.hex_23.Def_GroundTheory_PAdicHodge_UnramifiedFrob
import Definitions.hex_70.hex_37.Def_GroundTheory_PAdicHodge_WACommonKappa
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
open GroundTheory.PAdicHodge.WittTilt
open _root_.WittVector PhiGamma EigenWitt ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "W̄" => WittVector p (Fpbar p)
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)

theorem GroundTheory.PAdicHodge.WittTilt.exists_unramifiedToWFrac_rootOfUnity {ζ : unramifiedClosure p} {m : ℕ} (hm : 0 < m)
    (hc : m.Coprime p) (hζ : ζ ^ m = 1) :
    ∃ a : Fpbar p, a ^ m = 1 ∧
      unramifiedToWFrac p ζ = algebraMap W̄ (WFrac p) (teichmuller p a) := by sorry
