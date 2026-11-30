-- Prove2me | Theorems.hex_fa.hex_c7.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_mem_Mb_sq
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.mem_Mb_sq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:18:37.709901+00:00
-- url     : https://prove2.me/theorems/fac75fcc-6bdf-5140-8b09-feebe256c3cb
-- title:
--   Pullback Sections: mem Mb sq
-- statement:
--   The Pullback Sections construction uses the mem Mb sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/RegTieAsm.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/RegTieAsm.lean#L22-L25

import Definitions.hex_0f.hex_a6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_RegTie
import Definitions.hex_90.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_RegTieAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.mem_Mb_sq {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (l : Level H) :
    ((l.M ^ 2 : ℕ) : 𝓞 E) ∈ l.Mb ^ 2 := by sorry
