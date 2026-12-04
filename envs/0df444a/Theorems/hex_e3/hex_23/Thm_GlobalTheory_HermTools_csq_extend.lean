-- Prove2me | Theorems.hex_e3.hex_23.Thm_GlobalTheory_HermTools_csq_extend
-- name    : GlobalTheory.HermTools.csq_extend
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T20:15:01.449021+00:00
-- url     : https://prove2.me/theorems/e3233322-6c3b-5934-9af9-38310416cf41
-- title:
--   Herm Tools: csq extend
-- statement:
--   The Herm Tools construction uses the csq extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulBoundAtBaseChange.lean#L44-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulBoundAtBaseChange.lean#L44-L48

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

theorem GlobalTheory.HermTools.csq_extend {K E V V' : Type*} [Field K] [Field E] [AddCommGroup V] [Module K V] [AddCommGroup V']
    [Module E V'] {j : K →+* E} {ι : V →ₛₗ[j] V'} (hι : IsExtension ι) [FiniteDimensional K V] (h : HermFam K V)
    (τ : E →+* ℂ) {κ : Type*} [Fintype κ] (c : κ → ℂ) (v : κ → V) :
    csq (extend hι h) τ c (fun i => ι (v i)) = csq h (τ.comp j) c v := by sorry
