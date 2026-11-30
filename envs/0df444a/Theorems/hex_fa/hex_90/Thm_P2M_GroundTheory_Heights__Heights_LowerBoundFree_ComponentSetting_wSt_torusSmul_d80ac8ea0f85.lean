-- Prove2me | Theorems.hex_fa.hex_90.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ComponentSetting_wSt_torusSmul_d80ac8ea0f85
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_ComponentSetting_wSt_torusSmul_d80ac8ea0f85
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:37:07.825165+00:00
-- url     : https://prove2.me/theorems/fa9071dc-563e-5909-bbde-d7a44cfcb212
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Component Setting w St torus Smul d80ac8ea0f85: P2 M Ground Theory Heights  Heights Lower Bound Free Component Setting w St torus Smul d80ac8ea0f85
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Component Setting w St torus Smul d80ac8ea0f85 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Component Setting w St torus Smul d80ac8ea0f85 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PStokesLimitTp.lean#L19-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PStokesLimitTp.lean#L19-L34

import Mathlib
import Definitions.hex_0b.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPtsMonoSemipos
import Definitions.hex_38.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsTpIntegrandLimit
import Definitions.hex_fc.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsRegAboveWeight
import Definitions.hex_7a.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsTpCuspIntegrable
import Definitions.hex_09.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PStokesLimitTp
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
  {D : ComponentData II Ψ K ι Ω E} {O Lt : Type} [CommRing O] [AddCommGroup Lt] [Module O Lt]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_ComponentSetting_wSt_torusSmul_d80ac8ea0f85 (X : ComponentSetting D O Lt) (B p q : ℕ) (t t' : ℝ) (c : K → ℂ) (hc : ∀ k, c k ≠ 0)
    (z : (Σ k, ι k) → ℂ) (hz : z ∈ mcPts (mCoordIdeal D.y)) :
    X.wSt B p q t t' (torusSmul c z) = X.wSt B p q t t' z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«ComponentSetting».«wSt_torusSmul» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_ComponentSetting_wSt_torusSmul_d80ac8ea0f85
