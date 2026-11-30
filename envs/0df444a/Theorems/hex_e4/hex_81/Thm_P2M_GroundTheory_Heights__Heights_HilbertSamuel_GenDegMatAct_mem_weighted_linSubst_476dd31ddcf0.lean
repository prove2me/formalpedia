-- Prove2me | Theorems.hex_e4.hex_81.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegMatAct_mem_weighted_linSubst_476dd31ddcf0
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegMatAct_mem_weighted_linSubst_476dd31ddcf0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:21:49.031894+00:00
-- url     : https://prove2.me/theorems/e481587e-e505-5162-989c-ac333ca72ed8
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Deg Mat Act mem weighted lin Subst 476dd31ddcf0: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Deg Mat Act mem weighted lin Subst 476dd3
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Deg Mat Act mem weighted lin Subst 476dd31ddcf0 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Deg Mat Act mem weighted lin Subst 476dd31ddcf0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenDegMatAct.lean#L126-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenDegMatAct.lean#L126-L130

import Mathlib
import Definitions.hex_de.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenDegMatAct
import Definitions.hex_2c.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenDegMatAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenDegMatAct
variable {κ : Type} [Fintype κ]
open GroundTheory.Heights₂.Heights.NumbersDVR

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegMatAct_mem_weighted_linSubst_476dd31ddcf0 (B : Matrix (Ix κ) (Ix κ) ℚ) {m : Unit → ℕ} {f : MvPolynomial (Ix κ) ℚ}
    (hf : f ∈ weightedHomogeneousSubmodule ℚ (blockWeight (GlobalTheory κ)) m) :
    linSubst B f ∈ weightedHomogeneousSubmodule ℚ (blockWeight (GlobalTheory κ)) m := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenDegMatAct».«mem_weighted_linSubst» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegMatAct_mem_weighted_linSubst_476dd31ddcf0
