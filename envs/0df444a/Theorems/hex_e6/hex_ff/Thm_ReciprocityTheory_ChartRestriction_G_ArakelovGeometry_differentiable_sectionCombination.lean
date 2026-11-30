-- Prove2me | Theorems.hex_e6.hex_ff.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_differentiable_sectionCombination
-- name    : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.differentiable_sectionCombination
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:10:32.698818+00:00
-- url     : https://prove2.me/theorems/e6ff1e6a-ac9e-4a03-8cae-8c802a110062
-- title:
--   Arakelov Geometry: differentiable section Combination
-- statement:
--   The Arakelov Geometry construction uses the differentiable section Combination property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovGeometry/ExistsBoundIteratedFDerivCompact.lean#L177-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovGeometry/ExistsBoundIteratedFDerivCompact.lean#L177-L180

import Definitions.hex_53.hex_8b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AInterpSt
import Definitions.hex_8d.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeSt
import Definitions.hex_01.hex_c6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AParamSt
import Definitions.hex_fc.hex_44.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_MorseGenSt
import Definitions.hex_43.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_PenMet
import Definitions.hex_f4.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ExistsBoundIteratedFDerivCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.GeometryOfNumbersTheory MvPolynomial MeasureTheory
open scoped ContDiff

theorem ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.differentiable_sectionCombination {J : Type} [Fintype J] {r : ℕ} (b : Fin r → MvPolynomial J ℚ)
    (c : Fin r → ℂ) : Differentiable ℂ (fun z : J → ℂ => ∑ k, c k * secFun (b k) z) := by sorry
