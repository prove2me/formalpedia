-- Prove2me | Theorems.hex_e8.hex_60.Thm_GlobalTheory_PlaceInt_TrKappa_kappa_neg
-- name    : GlobalTheory.PlaceInt.TrKappa.kappa_neg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:17:06.719642+00:00
-- url     : https://prove2.me/theorems/e8607cff-3c00-5409-8b7c-35036a783dc4
-- title:
--   Tr Kappa: kappa neg
-- statement:
--   The Tr Kappa construction uses the kappa neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ProdSymmetricTranslationUnitsEqKappaRatio.lean#L410-L421
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ProdSymmetricTranslationUnitsEqKappaRatio.lean#L410-L421

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_e9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalModuleMatrixApplyPointsActionLaws
import Definitions.hex_8c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIntegralExponentialSimilitudeGauge
import Definitions.hex_5d.hex_29.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSymmetricTranslationUnitsEqKappaRatio
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open ReciprocityTheory.ChartRestriction.G.TB.WickVanishing GlobalTheory.PlaceInt.MatAct GlobalTheory.PlaceInt.Kappa
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.TrKappa
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {O : Type} [CommRing O] [StarRing O] {B : FB V d O}
  (K : Type) [Field K] [Algebra ℚ K] [Algebra V K]
variable {K}
variable {h : PS K 2 d} {w0 : O}
variable (hi : Function.Injective (algebraMap V K)) (hh : B.IsCanonGauge K h)
include hi hh

theorem GlobalTheory.PlaceInt.TrKappa.kappa_neg {jo : PS V 1 d} (hj : IsIota B K h w0 jo) {n : ℕ} {mu : Matrix (Fin n) (Fin n) O} {N : ℕ}
    {κ : PS V n d} (hκ : IsKappa B K h w0 mu N κ) {m : ℕ} (x : Fin n → SP B m) :
    evS (fun b => (-1 : O) • x b) κ * ∏ b, evS ![x b] jo ^ N = evS x κ * ∏ b, evS ![mv mu x b] jo := by sorry
