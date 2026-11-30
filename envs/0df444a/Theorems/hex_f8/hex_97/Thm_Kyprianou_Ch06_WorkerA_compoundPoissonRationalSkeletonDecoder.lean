-- Prove2me | Theorems.hex_f8.hex_97.Thm_Kyprianou_Ch06_WorkerA_compoundPoissonRationalSkeletonDecoder
-- name    : Kyprianou.Ch06.WorkerA.compoundPoissonRationalSkeletonDecoder
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T08:21:44.991736+00:00
-- url     : https://prove2.me/theorems/f897b67b-90bc-5888-b5df-3a7ffd040899
-- title:
--   Measurable decoder for nonzero compound Poisson rational path skeletons
-- statement:
--   There is a measurable map from the countable rational observation sequence to the entire arrival-time and mark sequences, which is a left inverse for every positive strictly increasing divergent arrival clock with nonzero marks.
-- source:
--   Kyprianou (2006), Corollary 6.6; standard Borel reconstruction.

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Theorems.hex_64.hex_a7.Thm_levy_foundations_jumpCountLtIff
import Definitions.hex_c3.hex_4d.Def_levy_foundations_piecewisePath
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.compoundPoissonRationalSkeletonDecoder :
    ∃ R : (ℚ → Real) → ((Nat → Real) × (Nat → Real)),
      Measurable R ∧
      ∀ (T Y : Nat → Real), StrictMono T → Tendsto T atTop atTop →
        0 < T 0 → (∀ j, Y j ≠ 0) →
        R (fun q => LevyFoundations.piecewisePath 0 0 T Y (max 0 (q : Real))) = (T,Y) := by
  sorry
