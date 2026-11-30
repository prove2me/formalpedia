-- Prove2me | Theorems.hex_e4.hex_a6.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_GeometricWindowBounds_geo_rel
-- name    : PositivityTheory.KB.SmoothPartitionUnityBasic.GeometricWindowBounds.geo_rel
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:24:04.908781+00:00
-- url     : https://prove2.me/theorems/e4a66e34-d530-415c-9718-4797264a1ba3
-- title:
--   Geometric Window Bounds: geo rel
-- statement:
--   The Geometric Window Bounds construction uses the geo rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/GeomQuarter.lean#L34-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/GeomQuarter.lean#L34-L52

import Mathlib
import Definitions.hex_78.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_GeomQuarter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.GeometricWindowBounds

theorem PositivityTheory.KB.SmoothPartitionUnityBasic.GeometricWindowBounds.geo_rel (T : Finset ℤ) {x0 B : ℝ} (hx0 : 0 < x0) (hB : 0 ≤ B) (f : ℤ → ℝ)
    (hf : ∀ n ∈ T, |f n| ≤ B * ((4 : ℝ) ^ n)⁻¹) (hz : ∀ n ∈ T, f n ≠ 0 → x0 < (4 : ℝ) ^ n) :
    |∑ n ∈ T, f n| ≤ 4 / 3 * B / x0 := by sorry
