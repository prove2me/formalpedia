-- Prove2me | Theorems.hex_e7.hex_99.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionStrictTailRegenerationV2
-- name    : Kyprianou.Ch06.Bridges.canonicalExcursionStrictTailRegenerationV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:52:40.632384+00:00
-- url     : https://prove2.me/theorems/e7998f18-0818-5f67-b047-547b64287644
-- title:
--   Conditional full excursion configuration regeneration at surviving labels
-- statement:
--   At any deterministic local-time level strictly before killing, the translated strict future excursion configuration, remaining lifetime and terminal excursion jointly have their original law independently of the pre-cut excursion configuration. The continuous and exponentially marked clocks are both included.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.canonicalExcursionStrictTailRegenerationV2
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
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
    let life := totalLocalTimeV2 L
    let term := terminalExcursionV2 X L
    let config := preterminalExcursionConfigurationV2 X L
    let actual : Omega → WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) :=
      fun w => (life w, term w, config w)
    let prior (s : NNReal) (w : Omega) :=
      (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}
    let tail (s : NNReal) (w : Omega) :
        WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) :=
      (if life w = ⊤ then ⊤ else ((life w).untopD 0-s : NNReal),
        term w, ((config w).restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map
          (fun a => (a.1-s,a.2)))
    ∀ (s : NNReal) (A : Set (Measure (NNReal × ExcursionMarkV2)))
      (B : Set (WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2))),
      MeasurableSet A → MeasurableSet B →
      P {w | (s : WithTop NNReal) < life w ∧ prior s w ∈ A ∧ tail s w ∈ B} =
        P {w | (s : WithTop NNReal) < life w ∧ prior s w ∈ A} *
          P {w | actual w ∈ B} := by
  sorry
