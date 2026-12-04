-- Prove2me | Theorems.hex_ee.hex_89.Thm_timeNormalizedOriginalSelectedUpcrossingKernelV1
-- name    : timeNormalizedOriginalSelectedUpcrossingKernelV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T22:54:52.754995+00:00
-- url     : https://prove2.me/theorems/ee893fa4-da63-53cb-b75d-8f55f1f37a06
-- title:
--   Unit-normalized actual ladders give the selected-time upcrossing kernel
-- statement:
--   For a non-compound-Poisson real Lévy process with unit time normalization and its actual bivariate ladder potentials, the original positive upcrossing overshoot on selected age and epoch rectangles has the renewal kernel obtained by marginalizing the quintuple law.
-- source:
--   Kyprianou (2006), Exercise 7.5, exact original positive overshoot selected-time kernel.

import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_f5.hex_06.Def_Kyprianou_Ch07_QuintuplePrePassageObservables
import Theorems.hex_0a.hex_77.Thm_strictUpcrossingPositiveOvershootSelectsUniqueTimeV1
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
import Theorems.hex_25.hex_f3.Thm_originalQuintupleCrossingSelectedTimeMarginalV1
import Theorems.hex_30.hex_c7.Thm_unitTimeLadderNormalisationDeterminesCharacteristicBoundaryV1
import Theorems.hex_0a.hex_4e.Thm_actualAdmissibleInverseLadderBivariateExponentOnAnySpaceV1
import Theorems.hex_ae.hex_a4.Thm_Kyprianou_Ch07_quintupleFirstPassageLaw
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06 Kyprianou.Ch07 Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem timeNormalizedOriginalSelectedUpcrossingKernelV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X Xleft : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Lup Ldown : NNReal → Omega → NNReal)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (U Uhat : Measure (NNReal × Real)) (Psi : Real → Complex)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hLeft : Kyprianou.Ch05.IsLeftLimitVersion P X Xleft)
    (hUp : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hDown : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum
       P F (fun t omega => -X t omega) Ldown)
    (hUPotential : ∀ C : Set (NNReal × Real), MeasurableSet C →
       U C = ∫⁻ s : Real in Set.Ici 0,
         P {omega | let tau :=
           Kyprianou.Ch06.inverseLocalTime Lup (Real.toNNReal s) omega
           tau ≠ ⊤ ∧
           ((tau.untopD 0),
            Kyprianou.Ch06.runningMaximum X (tau.untopD 0) omega) ∈ C}
          ∂volume)
    (hUhatPotential : ∀ C : Set (NNReal × Real), MeasurableSet C →
       Uhat C = ∫⁻ s : Real in Set.Ici 0,
         P {omega | let tau :=
           Kyprianou.Ch06.inverseLocalTime Ldown (Real.toNNReal s) omega
           tau ≠ ⊤ ∧
           ((tau.untopD 0),
            Kyprianou.Ch06.runningMaximum
              (fun t omega => -X t omega) (tau.untopD 0) omega) ∈ C}
          ∂volume)
    (hPsi : ∀ (t : NNReal) (theta : Real),
      (∫ omega, Complex.exp
        (Complex.I * (↑(theta * X t omega) : Complex)) ∂P) =
       Complex.exp (-(↑(t : Real) : Complex) * Psi theta))

    (hScale : Real.log (∫ w, let t := inverseLocalTime Lup 1 w
      if t = ⊤ then (0:ℝ) else Real.exp (-((t.untopD 0 : NNReal):ℝ)) ∂P) *
      Real.log (∫ w, let t := inverseLocalTime Ldown 1 w
      if t = ⊤ then (0:ℝ) else Real.exp (-((t.untopD 0 : NNReal):ℝ)) ∂P) = 1)
    (At As : Set NNReal) (ht : MeasurableSet At) (hs : MeasurableSet As)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    let V := (U.restrict (Prod.fst ⁻¹' As)).map Prod.snd
    let death : Omega → WithTop NNReal := fun _ => ⊤
    P {w | let t := Kyprianou.Ch05.passageFiniteTime X death x w
      Kyprianou.Ch05.PassageFinite X death x w ∧ y < X t w-x ∧
      (t-lastMaximumContactBeforeUpcrossing X x w) ∈ At ∧
      lastMaximumContactBeforeUpcrossing X x w ∈ As} =
    ∫⁻ g in Icc 0 x, ∫⁻ z : NNReal × ℝ in {z | z.1 ∈ At ∧ 0 ≤ z.2},
      Pi (Ioi (y+x-g+z.2)) ∂Uhat ∂V := by
  sorry
