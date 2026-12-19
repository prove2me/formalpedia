-- Prove2me | Theorems.hex_fa.hex_1c.Thm_GroundTheory_PAdicHodge_WAFrac_annRes_bcrisToAnn
-- name    : GroundTheory.PAdicHodge.WAFrac.annRes_bcrisToAnn
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T00:07:36.949086+00:00
-- url     : https://prove2.me/theorems/fa1c6e32-de54-5c87-94db-9abd1255e72e
-- title:
--   WAFrac: ann Res bcris To Ann
-- statement:
--   The WAFrac construction uses the ann Res bcris To Ann property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/AnnNormAcrisToAnnPosBig.lean#L39-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/AnnNormAcrisToAnnPosBig.lean#L39-L44

import Mathlib
import Definitions.hex_7f.hex_ab.Def_GroundTheory_PAdicHodge_WAFracAnnCris
import Definitions.hex_18.hex_84.Def_GroundTheory_PAdicHodge_AnnNormAcrisToAnnPosBig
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
open GroundTheory.PAdicHodge.WAFrac
open Laurent Filter Topology UniformSpace
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
variable {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}
variable {ρ1 : Set.Ioo (0 : ℝ) 1} {σ1 : Set.Ioc (0 : ℝ) ρ1} (h : (ρ1 : ℝ) ≤ ρ0)
  (hs : (σ0 : ℝ) ≤ σ1) (hσ : (p : ℝ)⁻¹ ≤ σ0)
set_option maxHeartbeats 1600000

theorem GroundTheory.PAdicHodge.WAFrac.annRes_bcrisToAnn (b : BCrisPlus ℂ_[p] p) :
    (𝓣).annRes h hs (bcrisToAnn hσ b) = bcrisToAnn (hσ.trans hs) b := by sorry
