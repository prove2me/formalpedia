-- Prove2me | Theorems.hex_e1.hex_cc.Thm_AtomicDecomposition_SurgeryEta
-- name    : AtomicDecomposition.SurgeryEta
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T13:55:42.269946+00:00
-- url     : https://prove2.me/theorems/e1cc244d-36ec-55e2-a61d-5cf0c47c4a36
-- title:
--   Atomic Decomposition: Surgery Eta
-- statement:
--   The Atomic Decomposition construction uses the Surgery Eta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Solution.lean#L150-L160
-- source:
--   https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Solution.lean#L150-L160

import Definitions.hex_4c.hex_5f.Def_Tablet_ApproximationMetric
import Definitions.hex_e2.hex_88.Def_Tablet_BBAssertion
import Definitions.hex_44.hex_6e.Def_Tablet_SurgeryEta
import Definitions.hex_ab.hex_22.Def_Tablet_C1SmallBall
import Definitions.hex_73.hex_8c.Def_Tablet_EtaRepeats
import Definitions.hex_0f.hex_88.Def_MetricSurgery_Solution
import Theorems.hex_95.hex_f3.Thm_ApproximationMetric
import Theorems.hex_92.hex_08.Thm_BBAssertion
import Theorems.hex_8e.hex_9e.Thm_C1SmallBall
import Theorems.hex_31.hex_b1.Thm_EtaRepeats
import Theorems.hex_91.hex_07.Thm_SurgeryEta

set_option autoImplicit false
open Set Filter Finset MeasureTheory ENNReal
open AtomicDecomposition

theorem AtomicDecomposition.SurgeryEta {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (GP : GeodesicPairing E) (γ : Curve E) (η : ℝ)
    (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hclosed : IsClosedCurve γ) (hpg : IsPiecewiseGeodesic γ) :
    ∃ (N : ℕ) (g : Fin N → Curve E), 0 < N ∧
      (∀ j, IsClosedCurve (g j)) ∧ (∀ j, IsPiecewiseGeodesic (g j)) ∧
      (∀ ω : Form1 E, curveCurrent γ ω = ∑ j, curveCurrent (g j) ω) ∧
      (∑ j, (g j).len) ≤ (1 + η) * γ.len ∧
      (∀ j, morreyNorm (curveMeasure (g j)) ≤ ENNReal.ofReal (522 / η ^ 2))
    := by sorry
