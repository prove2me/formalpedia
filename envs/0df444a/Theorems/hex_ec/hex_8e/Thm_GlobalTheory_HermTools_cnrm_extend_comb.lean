-- Prove2me | Theorems.hex_ec.hex_8e.Thm_GlobalTheory_HermTools_cnrm_extend_comb
-- name    : GlobalTheory.HermTools.cnrm_extend_comb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T20:26:42.608186+00:00
-- url     : https://prove2.me/theorems/ec8e2be6-763d-5fe6-b6f2-03066b5e0c8f
-- title:
--   Herm Tools: cnrm extend comb
-- statement:
--   The Herm Tools construction uses the cnrm extend comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulBoundAtBaseChange.lean#L50-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulBoundAtBaseChange.lean#L50-L55

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_97.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalizedPointHeightLatticeAlgebraMap
import Definitions.hex_25.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulBoundAtBaseChange
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.ChowHt GlobalTheory.Vanishing
open GlobalTheory GlobalTheory.HermTools

theorem GlobalTheory.HermTools.cnrm_extend_comb {K E V V' : Type*} [Field K] [Field E] [AddCommGroup V] [Module K V] [AddCommGroup V']
    [Module E V'] {j : K →+* E} {ι : V →ₛₗ[j] V'} (hι : IsExtension ι) [FiniteDimensional K V] (h : HermFam K V)
    (τ : E →+* ℂ) {κ μ : Type*} [Fintype κ] [Fintype μ] (c : κ → ℂ) (a : κ → μ → E) (v : μ → V) :
    cnrm (extend hι h) τ c (fun i => ∑ l, a i l • ι (v l)) =
      cnrm h (τ.comp j) (fun l => ∑ i, c i * τ (a i l)) v := by sorry
