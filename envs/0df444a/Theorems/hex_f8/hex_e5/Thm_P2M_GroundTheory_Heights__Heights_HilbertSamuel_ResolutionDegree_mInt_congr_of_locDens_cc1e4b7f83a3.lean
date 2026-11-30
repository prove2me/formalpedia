-- Prove2me | Theorems.hex_f8.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionDegree_mInt_congr_of_locDens_cc1e4b7f83a3
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionDegree_mInt_congr_of_locDens_cc1e4b7f83a3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:06:09.94446+00:00
-- url     : https://prove2.me/theorems/f8e5401a-0f5e-58d7-8aab-8cf3d667080e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Degree m Int congr of loc Dens cc1e4b7f83a3: P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Degree m Int congr of loc Dens
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Degree m Int congr of loc Dens cc1e4b7f83a3 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Degree m Int congr of loc Dens cc1e4b7f83a3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionDegree.lean#L31-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionDegree.lean#L31-L40

import Mathlib
import Definitions.hex_72.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionDegree
import Definitions.hex_f0.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFSExtension
import Definitions.hex_9c.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResolutionPotentials
import Definitions.hex_f6.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridge
import Definitions.hex_36.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFSMass
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_cf.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResolutionDegree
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M Filter Topology
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionDegree

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionDegree_mInt_congr_of_locDens_cc1e4b7f83a3 {e : ℕ} {X : Type*} [TopologicalSpace X] (A : FinHolAtlas e X)
    {Φ Ψ : Fin e → LocPot X} (h : ∀ j, ∀ y ∈ (A.chart j).target, locDens A Φ j y = locDens A Ψ j y)
    (g : X → ℝ) : mInt A Φ g = mInt A Ψ g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResolutionDegree».«mInt_congr_of_locDens» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionDegree_mInt_congr_of_locDens_cc1e4b7f83a3
