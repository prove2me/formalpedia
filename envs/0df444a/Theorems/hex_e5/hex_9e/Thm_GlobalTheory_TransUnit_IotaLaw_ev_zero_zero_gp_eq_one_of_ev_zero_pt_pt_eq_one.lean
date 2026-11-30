-- Prove2me | Theorems.hex_e5.hex_9e.Thm_GlobalTheory_TransUnit_IotaLaw_ev_zero_zero_gp_eq_one_of_ev_zero_pt_pt_eq_one
-- name    : GlobalTheory.TransUnit.IotaLaw.ev_zero_zero_gp_eq_one_of_ev_zero_pt_pt_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:36:08.433983+00:00
-- url     : https://prove2.me/theorems/e59e9901-1c36-5aaa-b847-8ad37603a9b3
-- title:
--   Iota Law: ev zero zero gp eq one of ev zero pt pt eq one
-- statement:
--   The Iota Law construction uses the ev zero zero gp eq one of ev zero pt pt eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/EvalIotaSeriesEqQuadraticInversionPartials.lean#L71-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/EvalIotaSeriesEqQuadraticInversionPartials.lean#L71-L78

import Mathlib
import Definitions.hex_bc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SmallPointsSubstitutionAlgHomSinglePoint
import Definitions.hex_28.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GaugeThirdDifferenceSymmetryIntegralExponentials
import Definitions.hex_77.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_EvalIotaSeriesEqQuadraticInversionPartials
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
open GlobalTheory.TransUnit
open ReciprocityTheory.ChartRestriction.G.TB.WickVanishing GlobalTheory.PlaceInt.ThetaInt
open GlobalTheory GlobalTheory.TransUnit GlobalTheory.TransUnit.IotaLaw
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {O : Type} [CommRing O] [StarRing O] {B : FB V d O} {n : ℕ}
variable (K : Type) [Field K] [Algebra ℚ K] [Algebra V K] {h : PS K 2 d}
omit [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]

theorem GlobalTheory.TransUnit.IotaLaw.ev_zero_zero_gp_eq_one_of_ev_zero_pt_pt_eq_one (hh : B.IsCanonGauge K h) (a : Pt K n d) (ha : GP a) : ev ![0, a] h = 0 := by sorry
