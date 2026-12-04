-- Prove2me | Theorems.hex_f2.hex_b2.Thm_nonlatticeRenewalInfiniteMeanBlackwellV1
-- name    : nonlatticeRenewalInfiniteMeanBlackwellV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:52:34.437964+00:00
-- url     : https://prove2.me/theorems/f2b2dae2-300c-506a-92a9-6c42ba2e962a
-- title:
--   nonlatticeRenewalInfiniteMeanBlackwellV1
-- statement:
--   Automatically extracted helper theorem nonlatticeRenewalInfiniteMeanBlackwellV1 from oversized parent candidate fad1015198408ba08ca8e3603c0e402b77d1cd83009725a0552b207c74889224.
-- source:
--   candidate-decomposition:ec206d21-3083-4fd0-a1ed-658452e9e426:fad1015198408ba08ca8e3603c0e402b77d1cd83009725a0552b207c74889224

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Mathlib
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal Topology
open MeasureTheory Set
open scoped ENNReal
open MeasureTheory Filter
open scoped NNReal ENNReal
open Set Kyprianou.Ch06 Kyprianou.Ch05
open scoped Topology

theorem nonlatticeRenewalInfiniteMeanBlackwellV1
    (A : Measure ℝ) [IsProbabilityMeasure A]
    (hSupport : A (Iio 0) = 0) (hNonLattice : Kyprianou.Ch05.NonLatticeMeasure A)
    (hMean : (∫⁻ y, ENNReal.ofReal y ∂A) = ⊤) :
    ∀ l : ℝ, 0 < l →
      Tendsto (fun x => ((Kyprianou.Ch05.renewalMeasure A) (Ioc x (x+l))).toReal)
        atTop (𝓝 0) := by sorry
