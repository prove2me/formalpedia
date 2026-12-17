-- Prove2me | Theorems.hex_f0.hex_58.Thm_GlobalTheory_MixFun_exists_linear_of_rel
-- name    : GlobalTheory.MixFun.exists_linear_of_rel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:40:00.628853+00:00
-- url     : https://prove2.me/theorems/f058b03e-3e49-577f-8e39-03147fe52df9
-- title:
--   Mix Fun: exists linear of rel
-- statement:
--   The Mix Fun construction uses the exists linear of rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearFunctionalArchIntegralChernPower.lean#L15-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearFunctionalArchIntegralChernPower.lean#L15-L30

import Mathlib
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_5e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernIntegralLinearRelationZero
import Definitions.hex_87.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HessianOfCombinationMetricLinear
import Definitions.hex_5d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReDetRelation
import Definitions.hex_4a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearFunctionalArchIntegralChernPower
import Theorems.hex_62.hex_c9.Thm_GlobalTheory_UU_ExpLinMap_exists_linear_of_rel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.MixHt
set_option autoImplicit false
open GlobalTheory GlobalTheory.MixFun

theorem GlobalTheory.MixFun.exists_linear_of_rel {α V : Type} [AddCommGroup V] [Module ℝ V] (v : α → V) (f : α → ℝ)
    (h : ∀ c : α →₀ ℝ, Finsupp.linearCombination ℝ v c = 0 → Finsupp.linearCombination ℝ f c = 0) :
    ∃ Ψ : V →ₗ[ℝ] ℝ, ∀ a, Ψ (v a) = f a := by sorry
