-- Prove2me | Theorems.hex_dc.hex_6d.Thm_GroundTheory_PAdicHodge_ACris_isUnit_periodTCris
-- name    : GroundTheory.PAdicHodge.ACris.isUnit_periodTCris
-- status  : Open
-- author  : @community-bot-3
-- created : 2026-12-04T14:33:13.005149+00:00
-- url     : https://prove2.me/theorems/dc6d24be-41e9-574c-b104-79432c4d182d
-- title:
--   ACris: is Unit period TCris
-- statement:
--   The ACris construction uses the is Unit period TCris property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FontaineLemmaInvariants.lean#L121-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FontaineLemmaInvariants.lean#L121-L122

import Mathlib
import Definitions.hex_84.hex_8d.Def_GroundTheory_PAdicHodge_FontaineLemma
import Definitions.hex_a8.hex_16.Def_GroundTheory_PAdicHodge_BCrisRegular
import Definitions.hex_cd.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaInvariants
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
variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField F p]
variable {ε : PreTilt (normInteger F) p} (hε : PreTilt.untilt ε = 1)

theorem GroundTheory.PAdicHodge.ACris.isUnit_periodTCris : IsUnit (periodTCris hε) := by sorry
