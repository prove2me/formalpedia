-- Prove2me | Theorems.hex_e7.hex_80.Thm_GlobalTheory_PlaceFormPt_coord_ext_of_injective
-- name    : GlobalTheory.PlaceFormPt.coord_ext_of_injective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:12:47.909564+00:00
-- url     : https://prove2.me/theorems/e78057e2-54ff-5ff7-b3eb-909aaee93737
-- title:
--   Place Form Pt: coord ext of injective
-- statement:
--   The Place Form Pt construction uses the coord ext of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/FormalGroupPointsOfIntegralChartSpec.lean#L189-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/FormalGroupPointsOfIntegralChartSpec.lean#L189-L210

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_eb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UniversalStatement
import Definitions.hex_ce.hex_13.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUniversalJetCoordinatesPullback
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_ff.hex_7b.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartDataPf
import Definitions.hex_a1.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupPointsOfIntegralChartSpec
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.PlaceFormPt
variable {V : Type} [CommRing V] [IsLocalRing V] {G : Over (Sp V)} [GrpObj G] {κ : Type}
variable [IsAdicComplete (maximalIdeal V) V]
omit [GrpObj G]

theorem GlobalTheory.PlaceFormPt.coord_ext_of_injective {z : GlobalTheory.PowGerm.JetPts G κ} {a a' : Sp V ⟶ G.left} {α α' : κ → V}
    (hα : ∀ i, α i ∈ maximalIdeal V) (hα' : ∀ i, α' i ∈ maximalIdeal V) (h : Coord z a α) (h' : Coord z a' α')
    {K : Type} [CommRing K] (i : V →+* K) (hi : Function.Injective i) (e : spMap i ≫ a = spMap i ≫ a') : a = a' := by sorry
