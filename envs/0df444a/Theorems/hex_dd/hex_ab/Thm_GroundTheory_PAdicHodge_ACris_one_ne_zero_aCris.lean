-- Prove2me | Theorems.hex_dd.hex_ab.Thm_GroundTheory_PAdicHodge_ACris_one_ne_zero_aCris
-- name    : GroundTheory.PAdicHodge.ACris.one_ne_zero_aCris
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:46:48.539529+00:00
-- url     : https://prove2.me/theorems/ddabfc49-5d93-562b-9d96-5bbeee7480f9
-- title:
--   ACris: one ne zero a Cris
-- statement:
--   The ACris construction uses the one ne zero a Cris property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisNewtonFrac.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisNewtonFrac.lean#L32-L36

import Mathlib
import Definitions.hex_30.hex_74.Def_GroundTheory_PAdicHodge_BCrisNewtonKey
import Definitions.hex_55.hex_8c.Def_GroundTheory_PAdicHodge_BCrisNewtonFrac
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
open GroundTheory.PAdicHodge.ACris
open _root_.WittVector Polynomial
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p

theorem GroundTheory.PAdicHodge.ACris.one_ne_zero_aCris : (1 : ACris ℂ_[p] p) ≠ 0 := by sorry
