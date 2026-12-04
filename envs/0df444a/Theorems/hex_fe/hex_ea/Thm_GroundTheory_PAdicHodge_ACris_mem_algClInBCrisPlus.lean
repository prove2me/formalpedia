-- Prove2me | Theorems.hex_fe.hex_ea.Thm_GroundTheory_PAdicHodge_ACris_mem_algClInBCrisPlus
-- name    : GroundTheory.PAdicHodge.ACris.mem_algClInBCrisPlus
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:50:45.743764+00:00
-- url     : https://prove2.me/theorems/feea912d-d293-56c8-a740-3500b8136f72
-- title:
--   ACris: mem alg Cl In BCris Plus
-- statement:
--   The ACris construction uses the mem alg Cl In BCris Plus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisPlusInvariants.lean#L181-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisPlusInvariants.lean#L181-L183

import Mathlib
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed
import Definitions.hex_9a.hex_1d.Def_GroundTheory_PAdicHodge_BCrisGalois
import Definitions.hex_0f.hex_84.Def_GroundTheory_PAdicHodge_BdRInvariants
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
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
open _root_.WittVector Polynomial
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "φW" => WittVector.frobeniusEquiv p (PreTilt (normInteger ℂ_[p]) p)

theorem GroundTheory.PAdicHodge.ACris.mem_algClInBCrisPlus {β : PadicAlgCl p} :
    β ∈ algClInBCrisPlus ↔ ∃ x : BCrisPlus ℂ_[p] p, iotaPlus ℂ_[p] p x = algClToBdR p β := by sorry
