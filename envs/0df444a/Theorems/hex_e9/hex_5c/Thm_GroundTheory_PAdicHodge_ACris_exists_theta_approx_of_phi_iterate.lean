-- Prove2me | Theorems.hex_e9.hex_5c.Thm_GroundTheory_PAdicHodge_ACris_exists_theta_approx_of_phi_iterate
-- name    : GroundTheory.PAdicHodge.ACris.exists_theta_approx_of_phi_iterate
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:55:07.047+00:00
-- url     : https://prove2.me/theorems/e95cc6b7-63da-5bbb-8391-df82325e3154
-- title:
--   ACris: exists theta approx of phi iterate
-- statement:
--   The ACris construction uses the exists theta approx of phi iterate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ACrisFrobFixed.lean#L253-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ACrisFrobFixed.lean#L253-L289

import Mathlib
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_0a.hex_04.Def_GroundTheory_PAdicHodge_UnramifiedClosure
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed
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
open _root_.WittVector
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]

theorem GroundTheory.PAdicHodge.ACris.exists_theta_approx_of_phi_iterate {y : ACris ℂ_[p] p} {N : ℕ} (hN : 1 ≤ N)
    (hy : (phi ℂ_[p] p)^[N] y = y) (m : ℕ) :
    ∃ u ∈ unramifiedClosure p,
      ‖((theta ℂ_[p] p y : normInteger ℂ_[p]) : ℂ_[p]) - (u : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ ^ m := by sorry
