-- Prove2me | Theorems.hex_f4.hex_74.Thm_Kyprianou_Ch08_StageB_halfline_killed_density_starting_laplace
-- name    : Kyprianou.Ch08.StageB.halfline_killed_density_starting_laplace
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:48:52.606949+00:00
-- url     : https://prove2.me/theorems/f474a59c-9049-5410-882f-ddc77aba2059
-- title:
--   Laplace transform in the initial capital of the half-line killed potential kernel
-- statement:
--   Fix a nonnegative terminal location y. The Laplace transform in positive starting capital x of the q-killed half-line potential density is the difference of the two exponentials at y with rates Φ(q) and β, divided by ψ(β)−q, for β>Φ(q). The transformed function is integrable.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch08 Kyprianou.Ch08.StageB

/-- The Laplace transform in the starting level of the half-line killed
potential density. This is the deterministic step for integrating a
lower exit by a jump against the negative jump tail. -/

theorem Kyprianou.Ch08.StageB.halfline_killed_density_starting_laplace (ψ : ℝ → ℝ) (q : ℝ) (W : ℝ → ℝ) (hW : IsQScale ψ q W)
    (β y : ℝ) (hβ : Phi ψ q < β) (hy : 0 ≤ y) :
    IntegrableOn (fun x : ℝ => Real.exp (-β * x) * killedHalflineDensity ψ q W x y)
      (Ioi 0) ∧
    (∫ x in Ioi (0 : ℝ),
      Real.exp (-β * x) * killedHalflineDensity ψ q W x y ∂volume) =
      (Real.exp (-(Phi ψ q) * y) - Real.exp (-β * y)) / (ψ β - q) := by sorry
