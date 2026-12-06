-- Prove2me | Theorems.hex_ea.hex_ad.Thm_GroundTheory_PAdicHodge_ACris_mem_fracBCris_of_mem_maxUnramified
-- name    : GroundTheory.PAdicHodge.ACris.mem_fracBCris_of_mem_maxUnramified
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:00:28.41614+00:00
-- url     : https://prove2.me/theorems/eaad9a40-c90f-5d7f-ad19-837cd92026ff
-- title:
--   ACris: mem frac BCris of mem max Unramified
-- statement:
--   The ACris construction uses the mem frac BCris of mem max Unramified property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisNewton.lean#L118-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisNewton.lean#L118-L125

import Mathlib
import Definitions.hex_55.hex_8c.Def_GroundTheory_PAdicHodge_BCrisNewtonFrac
import Definitions.hex_a8.hex_16.Def_GroundTheory_PAdicHodge_BCrisRegular
import Definitions.hex_e5.hex_87.Def_GroundTheory_PAdicHodge_BCrisNewton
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
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
set_option maxHeartbeats 1600000

theorem GroundTheory.PAdicHodge.ACris.mem_fracBCris_of_mem_maxUnramified {k : PadicAlgCl p} (hk : k ∈ maxUnramified p K) :
    algClToBdRField p k ∈ fracBCris hε hζ ∧
      ∀ σ : Gal(PadicAlgCl p/K), σ • algClToBdRField p k = algClToBdRField p k := by sorry
