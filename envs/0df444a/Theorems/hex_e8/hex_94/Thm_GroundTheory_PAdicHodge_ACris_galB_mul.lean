-- Prove2me | Theorems.hex_e8.hex_94.Thm_GroundTheory_PAdicHodge_ACris_galB_mul
-- name    : GroundTheory.PAdicHodge.ACris.galB_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:11:47.85297+00:00
-- url     : https://prove2.me/theorems/e8944274-c522-5d9a-bb30-d26a7f07d2b9
-- title:
--   ACris: gal B mul
-- statement:
--   The ACris construction uses the gal B mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisGalois.lean#L113-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisGalois.lean#L113-L115

import Mathlib
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_9a.hex_1d.Def_GroundTheory_PAdicHodge_BCrisGalois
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
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)

theorem GroundTheory.PAdicHodge.ACris.galB_mul (σ τ : Gal(PadicAlgCl p/K)) :
    galB hε (σ * τ) = (galB hε σ).comp (galB hε τ) := by sorry
