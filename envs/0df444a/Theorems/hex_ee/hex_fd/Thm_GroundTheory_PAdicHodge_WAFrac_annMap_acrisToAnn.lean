-- Prove2me | Theorems.hex_ee.hex_fd.Thm_GroundTheory_PAdicHodge_WAFrac_annMap_acrisToAnn
-- name    : GroundTheory.PAdicHodge.WAFrac.annMap_acrisToAnn
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:07:15.540974+00:00
-- url     : https://prove2.me/theorems/eefdbf69-ae05-5070-8ea2-c0e3f6a61e80
-- title:
--   WAFrac: ann Map acris To Ann
-- statement:
--   The WAFrac construction uses the ann Map acris To Ann property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/AnnNormAcrisToAnnPosBig.lean#L70-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/AnnNormAcrisToAnnPosBig.lean#L70-L76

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
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)} (hσ : (p : ℝ)⁻¹ ≤ σ0)
set_option maxHeartbeats 1600000

theorem GroundTheory.PAdicHodge.WAFrac.annMap_acrisToAnn (σ : Gal(PadicAlgCl p/K)) (a : ACris ℂ_[p] p) :
    (galIso σ).annMap (acrisToAnn hσ a) = acrisToAnn hσ (galCris σ a) := by sorry
