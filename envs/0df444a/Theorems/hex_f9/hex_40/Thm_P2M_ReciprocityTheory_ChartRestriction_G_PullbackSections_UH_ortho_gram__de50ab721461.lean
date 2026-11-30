-- Prove2me | Theorems.hex_f9.hex_40.Thm_P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_UH_ortho_gram__de50ab721461
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_UH_ortho_gram__de50ab721461
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:21:19.297724+00:00
-- url     : https://prove2.me/theorems/f940a7fd-55bc-5e13-a1e3-13351a6eb9ce
-- title:
--   P2 M Reciprocity Theory Chart Restriction G Pullback Sections UH ortho gram  de50ab721461: P2 M Reciprocity Theory Chart Restriction G Pullback Sections UH ortho gram  de50ab721461
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G Pullback Sections UH ortho gram  de50ab721461 construction uses the P2 M Reciprocity Theory Chart Restriction G Pullback Sections UH ortho gram  de50ab721461 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/UnitHmB.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/UnitHmB.lean#L35-L39

import Definitions.hex_69.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicCoefficientSplitting
import Definitions.hex_09.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PetersonNormSubspace
import Definitions.hex_61.hex_99.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_UnitHmB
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.UH
open NumberField ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Complex
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_UH_ortho_gram__de50ab721461 (X : Data E r) (x : Frame X.Ψ r) (hx : X.IsOrtho x) (τ : X.Ψ) (a b : Fin r) :
    hermC τ.1 X.Gm (col (mat x τ) a) (col (mat x τ) b) = if a = b then ((sgn X.p0 a : ℝ) : ℂ) else 0 := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«PullbackSections».«UH».«ortho_gram'» := P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_UH_ortho_gram__de50ab721461
