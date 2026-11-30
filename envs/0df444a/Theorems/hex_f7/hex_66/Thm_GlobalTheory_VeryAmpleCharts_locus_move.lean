-- Prove2me | Theorems.hex_f7.hex_66.Thm_GlobalTheory_VeryAmpleCharts_locus_move
-- name    : GlobalTheory.VeryAmpleCharts.locus_move
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:17:53.064621+00:00
-- url     : https://prove2.me/theorems/f7664d02-3852-5b53-9dbb-f23261dc85e1
-- title:
--   Very Ample Charts: locus move
-- statement:
--   The Very Ample Charts construction uses the locus move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/AppLESurjective.lean#L41-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/AppLESurjective.lean#L41-L56

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Complex Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators Real
open GlobalTheory GlobalTheory.VeryAmpleCharts
variable {X Y : Scheme.{0}} (L : LB X) (N : ℕ) {u : Y ⟶ X} {ψ : X ⟶ Y} (hψ : ψ ≫ u = 𝟙 X)

theorem GlobalTheory.VeryAmpleCharts.locus_move (hL : L.IsLB) (s : (tens L N u).Sec) :
    Out.nonzeroLocus (move L N hψ s) = ψ ⁻¹ᵁ Out.nonzeroLocus s := by sorry
