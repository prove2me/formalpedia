-- Prove2me | Theorems.hex_fd.hex_a7.Thm_PositivityTheory_RgJS_ElementarySymmetricRelation_coeff_prod_one_sub
-- name    : PositivityTheory.RgJS.ElementarySymmetricRelation.coeff_prod_one_sub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:34:03.070672+00:00
-- url     : https://prove2.me/theorems/fda75bc4-880a-57ac-b021-d27dea02f0be
-- title:
--   Elementary Symmetric Relation: coeff prod one sub
-- statement:
--   The Elementary Symmetric Relation construction uses the coeff prod one sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/ProductCoefficients/ElementaryRelationOfGenerating.lean#L50-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/ProductCoefficients/ElementaryRelationOfGenerating.lean#L50-L70

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_6d.hex_f2.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_ProductCoefficients_ElementaryRelationOfGenerating
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset PowerSeries
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.ElementarySymmetricRelation
variable {m : ℕ}

theorem PositivityTheory.RgJS.ElementarySymmetricRelation.coeff_prod_one_sub (s : Finset (Fin m)) (α : Fin m → ℂ) (b : ℕ) :
    coeff b (∏ l ∈ s, (1 - C (α l) * X : PowerSeries ℂ)) =
      (-1) ^ b * ∑ S ∈ s.powersetCard b, ∏ l ∈ S, α l := by sorry
