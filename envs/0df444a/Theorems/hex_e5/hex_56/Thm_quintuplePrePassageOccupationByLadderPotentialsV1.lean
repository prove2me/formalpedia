-- Prove2me | Theorems.hex_e5.hex_56.Thm_quintuplePrePassageOccupationByLadderPotentialsV1
-- name    : quintuplePrePassageOccupationByLadderPotentialsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:15:46.935045+00:00
-- url     : https://prove2.me/theorems/e5565b13-d47a-527d-90b6-d00c550f9b6d
-- title:
--   quintuplePrePassageOccupationByLadderPotentialsV1
-- statement:
--   Automatically extracted helper theorem quintuplePrePassageOccupationByLadderPotentialsV1 from oversized parent candidate 63e0c920080a36209c323263a68b1ef070eb2df869fc4db7cd44ac14baab4cb2.
-- source:
--   candidate-decomposition:aea4c7ed-4d67-448e-b38c-170a239bddcd:63e0c920080a36209c323263a68b1ef070eb2df869fc4db7cd44ac14baab4cb2

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_f5.hex_06.Def_Kyprianou_Ch07_QuintuplePrePassageObservables
open MeasureTheory Filter Classical Kyprianou.Ch07
open scoped NNReal ENNReal
set_option autoImplicit false

theorem quintuplePrePassageOccupationByLadderPotentialsV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X Xleft : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Lup Ldown : NNReal → Omega → NNReal)
    (b : Real) (sigma2 : NNReal)
    (Pi : Measure Real)
    (U Uhat : Measure (NNReal × Real))
    (Psi : Real → Complex)
    (kappaUp kappaDown : Complex → Complex)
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
    (hUpCharacteristic : ∀ (t : NNReal) (theta : Real),
      (∫ omega,
        let tau := Kyprianou.Ch06.inverseLocalTime Lup t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp
          (Complex.I * (theta : Complex) *
            (↑(Kyprianou.Ch06.runningMaximum X
              (tau.untopD 0) omega) : Complex)) ∂P) =
        Complex.exp (-((t : Real) : Complex) *
          kappaUp (-(Complex.I * (theta : Complex)))))
    (hDownCharacteristic : ∀ (t : NNReal) (theta : Real),
      (∫ omega,
        let tau := Kyprianou.Ch06.inverseLocalTime Ldown t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp
          (-(Complex.I * (theta : Complex)) *
            (↑(Kyprianou.Ch06.runningMaximum
              (fun s w => -X s w) (tau.untopD 0) omega) : Complex)) ∂P) =
        Complex.exp (-((t : Real) : Complex) *
          kappaDown (Complex.I * (theta : Complex))))
    (hWienerHopfNormalisation : ∀ theta : Real,
      kappaUp (-(Complex.I * (theta : Complex))) *
        kappaDown (Complex.I * (theta : Complex)) = Psi theta) :
    ∀ x : Real, 0 < x →
      ∀ (At As : Set NNReal) (Au Av Ay : Set Real),
      MeasurableSet At → MeasurableSet As →
      MeasurableSet Au → MeasurableSet Av → MeasurableSet Ay →
      (∀ u : Real, u ∈ Au → 0 < u) →
      (∀ v : Real, v ∈ Av → 0 ≤ v) →
      (∀ y : Real, y ∈ Ay → 0 ≤ y ∧ y ≤ x) →
      ∫⁻ omega, ∫⁻ u : Real in Set.Ioi 0,
        let t := Real.toNNReal u
        let g := sSup {r : NNReal | r < t ∧ X r omega = Kyprianou.Ch06.runningMaximum X r omega}
        let high := sSup {h : Real | ∃ r : NNReal, r < t ∧ h = X r omega}
        let drawdown := high - Xleft t omega
        if (t - g) ∈ At ∧ g ∈ As ∧ 0 ≤ high ∧ high ≤ x ∧ 0 ≤ drawdown ∧
           (x - high) ∈ Ay ∧ (x - high + drawdown) ∈ Av
        then Pi {z : Real |
           0 < z - (x - high + drawdown) ∧ z - (x - high + drawdown) ∈ Au}
        else 0 ∂volume ∂P =
      ∫⁻ sh : NNReal × Real in
        {sh | sh.1 ∈ As ∧ 0 ≤ sh.2 ∧ sh.2 ≤ x},
        (∫⁻ tz : NNReal × Real in
          {tz | tz.1 ∈ At ∧ 0 ≤ tz.2},
          (if (x - sh.2) ∈ Ay ∧
              (x - sh.2 + tz.2) ∈ Av
           then Pi {z : Real |
             0 < z - (x - sh.2 + tz.2) ∧
             z - (x - sh.2 + tz.2) ∈ Au}
           else 0) ∂Uhat) ∂U := by sorry
