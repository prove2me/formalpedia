-- Prove2me | Theorems.hex_fb.hex_a7.Thm_GroundTheory_PAdicHodge_WAFrac_extMap_normPtExt
-- name    : GroundTheory.PAdicHodge.WAFrac.extMap_normPtExt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:03:50.270366+00:00
-- url     : https://prove2.me/theorems/fba74230-8aa9-58d7-a155-2a5aa58a3e9e
-- title:
--   WAFrac: ext Map norm Pt Ext
-- statement:
--   The WAFrac construction uses the ext Map norm Pt Ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracOrbit.lean#L151-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracOrbit.lean#L151-L155

import Mathlib
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_42.hex_b9.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialV
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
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
open _root_.WittVector WittTilt PhiGamma TeichLift UniformSpace WAEval WAPeriodT WABridge Filter
  Topology
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}

theorem GroundTheory.PAdicHodge.WAFrac.extMap_normPtExt (σ : Gal(PadicAlgCl p/K)) (P : (𝓣).Pt) (ρ : Set.Ioo (0 : ℝ) 1) :
    (galIso σ).extMap ρ ((𝓣).normPtExt P.2 ρ) = (𝓣).normPtExt (galPt σ P).2 ρ := by sorry
