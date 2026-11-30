-- Prove2me | Theorems.hex_e1.hex_ef.Thm_Kyprianou_Ch06_ascendingLadderSubordinatorDichotomyV3
-- name    : Kyprianou.Ch06.ascendingLadderSubordinatorDichotomyV3
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:44:44.957817+00:00
-- url     : https://prove2.me/theorems/e1efb823-d52c-568b-bf7a-337d5b518757
-- title:
--   Theorem 6.10: killed or unkilled ascending ladder process (source and measurability correction) (genuine path-space witness)
-- statement:
--   For a Lévy process with admissible local time at the running maximum: first establish the zero-one law for globally bounded running maximum (equivalently finite limsup at infinity); (i) in the unbounded-upward case establish that the complete pair (inverse local time, ladder height) is a joint bivariate subordinator; (ii) in the bounded-upward case show total local time has Exp(q) law for some q>0 and identify the stopped ladder pair in every finite-dimensional distribution with a genuine bivariate subordinator killed at an independent Exp(q) time. The two subordinator coordinates are allowed to be dependent. The identically zero Lévy process has bounded running maximum and unlimited canonical local time. It therefore requires an explicit un-killed alternative to the printed exponentially-killed dichotomy. The usual Lévy filtration, measurable extended-coordinate cemetery, and full joint killed path/lifetime law are explicit. The witnessing subordinator is defined on the subtype of zero-starting nondecreasing cadlag bivariate paths with the trace product sigma algebra, paired with an independent lifetime.
-- source:
--   Kyprianou (2006), Theorem 6.10, printed pp. 149–150; physical PDF p. 80.

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06

/-- Theorem 6.10: the event of bounded running supremum has probability
zero or one. If it has probability zero, the entire inverse-local-time
and ascending-ladder-height pair has the law of a bivariate subordinator.
If it has probability one, local time is exponentially killed and the
pair is a bivariate subordinator killed at the same independent
exponential time. The two coordinates need not be independent. -/
theorem ascendingLadderSubordinatorDichotomyV3
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} =
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) :
    let Path := {p : NNReal → NNReal × NNReal //
      p 0 = (0, 0) ∧
      Monotone (fun t : NNReal => (p t).1) ∧
      Monotone (fun t : NNReal => (p t).2) ∧
      ∀ t : NNReal, ContinuousWithinAt p (Set.Ici t) t ∧
        (t = 0 ∨ ∃ x : NNReal × NNReal,
          Tendsto p (nhdsWithin t (Set.Iio t)) (nhds x))}
    let bounded : Set Omega :=
      {omega | BddAbove (Set.range (fun t : NNReal => X t omega))}
    let totalLocalTime : Omega → WithTop NNReal := fun omega =>
      sSup ((fun t : NNReal => (L t omega : WithTop NNReal)) '' Set.univ)
    let ladder : NNReal → Omega → NNReal × NNReal := fun t omega =>
      ((inverseLocalTime L t omega).untopD 0,
        (runningMaximum X
          ((inverseLocalTime L t omega).untopD 0) omega).toNNReal)
    let killed : Omega → NNReal → WithTop NNReal × WithTop NNReal :=
      fun omega t => if (t : WithTop NNReal) < totalLocalTime omega then
        (((ladder t omega).1 : WithTop NNReal), ((ladder t omega).2 : WithTop NNReal))
      else (⊤, ⊤)
    Measurable totalLocalTime ∧ Measurable killed ∧
    (∀ᵐ omega ∂P, ∀ t : NNReal,
      (t : WithTop NNReal) < totalLocalTime omega →
      inverseLocalTime L t omega ≠ ⊤) ∧
    (P bounded = 0 ∨ P bounded = 1) ∧
    (P bounded = 0 →
      (∀ᵐ omega ∂P, ∀ t : NNReal,
        inverseLocalTime L t omega ≠ ⊤) ∧
      IsBivariateSubordinator P ladder) ∧
    (P bounded = 1 →
      (P {omega | ∀ t : NNReal, X t omega = 0} = 1 ∧
        (∀ᵐ omega ∂P, totalLocalTime omega = ⊤) ∧
        IsBivariateSubordinator P ladder) ∨
      (∃ q : Real, 0 < q ∧
        (∀ t : NNReal,
          P {omega | (t : WithTop NNReal) < totalLocalTime omega} =
            ENNReal.ofReal (Real.exp (-q * (t : Real)))) ∧
        ∃ Q : Measure (Path × NNReal),
          IsProbabilityMeasure Q ∧
          IsBivariateSubordinator Q (fun t z => z.1.1 t) ∧
          (∀ t : NNReal,
            Q {z | t < z.2} =
              ENNReal.ofReal (Real.exp (-q * (t : Real)))) ∧
          (∀ (k : Nat) (times : Fin k → NNReal)
            (A : Fin k → Set (NNReal × NNReal)) (B : Set NNReal),
            (∀ i, MeasurableSet (A i)) → MeasurableSet B →
            Q {z | z.2 ∈ B ∧
              (∀ i : Fin k, z.1.1 (times i) ∈ A i)} =
              Q {z | z.2 ∈ B} *
              Q {z | ∀ i : Fin k, z.1.1 (times i) ∈ A i}) ∧
          (∀ (k : Nat) (times : Fin k → NNReal)
            (A : Fin k → Set (WithTop NNReal × WithTop NNReal)),
            (∀ i, MeasurableSet (A i)) →
            P {omega | ∀ i : Fin k, killed omega (times i) ∈ A i} =
            Q {z | ∀ i : Fin k,
              (if times i < z.2 then
                (((z.1.1 (times i)).1 : WithTop NNReal),
                 ((z.1.1 (times i)).2 : WithTop NNReal))
               else (⊤, ⊤)) ∈ A i}) ∧
          Measure.map (fun omega => (totalLocalTime omega, killed omega)) P =
            Measure.map (fun z : Path × NNReal =>
              ((z.2 : WithTop NNReal), fun t : NNReal =>
                if t < z.2 then
                  (((z.1.1 t).1 : WithTop NNReal), ((z.1.1 t).2 : WithTop NNReal))
                else (⊤, ⊤))) Q)) := by
  sorry

end Kyprianou.Ch06
