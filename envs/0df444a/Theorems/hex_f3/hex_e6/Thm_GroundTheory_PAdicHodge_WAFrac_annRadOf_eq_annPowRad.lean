-- Prove2me | Theorems.hex_f3.hex_e6.Thm_GroundTheory_PAdicHodge_WAFrac_annRadOf_eq_annPowRad
-- name    : GroundTheory.PAdicHodge.WAFrac.annRadOf_eq_annPowRad
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T00:07:15.49477+00:00
-- url     : https://prove2.me/theorems/f3e6dc6f-814e-5af4-a8a1-62c839ae1d21
-- title:
--   WAFrac: ann Rad Of eq ann Pow Rad
-- statement:
--   The WAFrac construction uses the ann Rad Of eq ann Pow Rad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/AnnNormAcrisToAnnPosBig.lean#L140-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/AnnNormAcrisToAnnPosBig.lean#L140-L144

import Mathlib
import Definitions.hex_7f.hex_ab.Def_GroundTheory_PAdicHodge_WAFracAnnCris
import Definitions.hex_18.hex_84.Def_GroundTheory_PAdicHodge_AnnNormAcrisToAnnPosBig
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob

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
variable {ρ1 : Set.Ioo (0 : ℝ) 1} {σ1 : Set.Ioc (0 : ℝ) ρ1}
  (h : (ρ1 : ℝ) ≤ (frob ℂ_[p] p).powRadius ρ0) (hs : (((frob ℂ_[p] p).powRad σ0 :
    Set.Ioc (0 : ℝ) ((frob ℂ_[p] p).powRadius ρ0)) : ℝ) ≤ σ1)
  (hσ : (p : ℝ)⁻¹ ≤ σ0) (hσ1 : (p : ℝ)⁻¹ ≤ σ1)
omit hσ hσ1

theorem GroundTheory.PAdicHodge.WAFrac.annRadOf_eq_annPowRad (r : AnnRad ρ1 σ1) :
    annRadOf h hs r = (frob ℂ_[p] p).annPowRad (⟨(r : ℝ) ^ ((p : ℝ)⁻¹), rad_rpow_mem h hs r⟩ : AnnRad ρ0 σ0) := by sorry
