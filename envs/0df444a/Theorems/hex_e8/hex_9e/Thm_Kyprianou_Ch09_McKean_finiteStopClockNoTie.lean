-- Prove2me | Theorems.hex_e8.hex_9e.Thm_Kyprianou_Ch09_McKean_finiteStopClockNoTie
-- name    : Kyprianou.Ch09.McKean.finiteStopClockNoTie
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:58:12.481719+00:00
-- url     : https://prove2.me/theorems/e89e7344-012d-5954-9924-b9c0c1e13ef6
-- title:
--   Independent atomless clock cannot equal a finite random stopping time
-- statement:
--   On the product law of an arbitrary measurable extended stop and an independent clock with no finite atoms, the two times are not equal at finite times, almost surely.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal
set_option autoImplicit false

/-- An independent clock with no finite atoms does not tie any genuinely
finite value of a measurable extended stop. Both may be infinite. -/

theorem Kyprianou.Ch09.McKean.finiteStopClockNoTie {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : Measure (WithTop ℝ≥0)) [SFinite M] (τ : Ω → WithTop ℝ≥0)
    (hτ : Measurable τ) (hAtom : ∀ t : ℝ≥0, M {(t : WithTop ℝ≥0)} = 0) :
    ∀ᵐ p : Ω × WithTop ℝ≥0 ∂(P.prod M), τ p.1 = ⊤ ∨ τ p.1 ≠ p.2 := by sorry
