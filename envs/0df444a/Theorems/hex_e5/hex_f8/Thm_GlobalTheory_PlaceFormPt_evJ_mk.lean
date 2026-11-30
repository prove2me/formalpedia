-- Prove2me | Theorems.hex_e5.hex_f8.Thm_GlobalTheory_PlaceFormPt_evJ_mk
-- name    : GlobalTheory.PlaceFormPt.evJ_mk
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:33:12.523549+00:00
-- url     : https://prove2.me/theorems/e5f8ba31-b05e-42cc-ae4b-a41dca0a4c5e
-- title:
--   Place Form Pt: ev J mk
-- statement:
--   The Place Form Pt construction uses the ev J mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/FormalGroupPointsOfIntegralChartSpec.lean#L121-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/FormalGroupPointsOfIntegralChartSpec.lean#L121-L125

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

theorem GlobalTheory.PlaceFormPt.evJ_mk (α : κ → V) (hα : ∀ i, α i ∈ maximalIdeal V) (m : ℕ) (q : MvPolynomial κ V) :
    evJ α hα m (Ideal.Quotient.mk _ q) = Ideal.Quotient.mk _ (MvPolynomial.aeval α q) := by sorry
