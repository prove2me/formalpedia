-- Prove2me | Theorems.hex_ea.hex_2f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_MLI_absNorm_smul_eq
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.MLI.absNorm_smul_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:06:51.758957+00:00
-- url     : https://prove2.me/theorems/ea2f68d6-05f2-5079-ac8f-8093dbbd763a
-- title:
--   MLI: abs Norm smul eq
-- statement:
--   The MLI construction uses the abs Norm smul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ModelLatIn.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ModelLatIn.lean#L12-L16

import Definitions.hex_32.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ModelLat
import Definitions.hex_d0.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_ExistsSmallMemIdeal
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_bb.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatIn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.MLI
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj
open scoped Pointwise

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.MLI.absNorm_smul_eq {E : Type} [Field E] [NumberField E] (σ : E ≃ₐ[ℚ] E) (I : Ideal (𝓞 E)) :
    Ideal.absNorm (σ • I) = Ideal.absNorm I := by sorry
