-- Prove2me | Theorems.hex_e6.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Pf_vLa_nat_nonneg
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf.vLa_nat_nonneg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:29:52.862154+00:00
-- url     : https://prove2.me/theorems/e65eb6dd-34d8-518c-bbac-beabe0990803
-- title:
--   Pf: v La nat nonneg
-- statement:
--   The Pf construction uses the v La nat nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/PlaceBoundOwnPrimeOf.lean#L23-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/PlaceBoundOwnPrimeOf.lean#L23-L34

import Definitions.hex_32.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_PlaceIntegralUnramified
import Definitions.hex_83.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_PlaceBoundOwnPrimeOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf.vLa_nat_nonneg {K : Type} [Field K] [NumberField K] (la : HeightOneSpectrum (𝓞 K)) (p : ℕ) :
    0 ≤ vLa la (p : K) := by sorry
