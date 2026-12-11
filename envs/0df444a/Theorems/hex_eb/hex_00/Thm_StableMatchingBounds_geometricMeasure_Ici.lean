-- Prove2me | Theorems.hex_eb.hex_00.Thm_StableMatchingBounds_geometricMeasure_Ici
-- name    : StableMatchingBounds.geometricMeasure_Ici
-- status  : Proved
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:26:26.033914+00:00
-- url     : https://prove2.me/theorems/eb005cd4-9424-5e6c-9a67-1fdb7b415d44
-- title:
--   Tail of a geometric law on the nonnegative integers
-- statement:
--   For $0<x<1$ and a natural threshold $k$, a geometric variable $G$ on the nonnegative integers with success probability $x$ satisfies
--
--   $$
--   \mathbb P(G\ge k)=(1-x)^k.
--   $$
--
--   The equality is also valid at $k=0$.
-- source:
--   Lean source: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/GeometricBenchmark/Independent.lean#L35-L61
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Notation
import Definitions.hex_db.hex_1d.Def_StableMatchingBounds_GeometricBenchmark_Independent

open MeasureTheory ProbabilityTheory

open scoped ENNReal

open StableMatchingBounds

theorem StableMatchingBounds.geometricMeasure_Ici {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    geometricMeasure ⟨x, hx.1.le, hx.2.le⟩ (Set.Ici k) =
      ENNReal.ofReal ((1 - x) ^ k) := by sorry
