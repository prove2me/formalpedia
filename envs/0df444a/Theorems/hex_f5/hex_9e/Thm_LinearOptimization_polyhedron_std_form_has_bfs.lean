-- Prove2me | Theorems.hex_f5.hex_9e.Thm_LinearOptimization_polyhedron_std_form_has_bfs
-- name    : LinearOptimization.polyhedron_std_form_has_bfs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-08-04T13:55:04.591366+00:00
-- url     : https://prove2.me/theorems/f59e691e-0ed7-492d-bdeb-a81d2b063182
-- title:
--   Existence of basic feasible solutions for bounded and standard-form polyhedra
-- statement:
--   **(Corollary 2.2)** Every nonempty bounded polyhedron and every nonempty polyhedron in standard form has at least one basic feasible solution.
-- source:
--   Bertsimas & Tsitsiklis, Introduction to Linear Optimization, Athena Scientific, 1997, Corollary 2.2, p. 65

import Definitions.hex_d3.hex_bc.Def_Polyhedron
import Definitions.hex_22.hex_c5.Def_BasicSolution


/-- **B&T Corollary 2.2 (p. 65).** Every nonempty bounded general-form
polyhedron, and every nonempty standard-form polyhedron, has at least one
basic feasible solution (with respect to its presentation). -/

theorem LinearOptimization.polyhedron_std_form_has_bfs {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    ((polyhedron A b).Nonempty → IsBoundedSet (polyhedron A b) →
      ∃ x, IsBasicFeasibleSolution (generalFormSystem A b) x) ∧
    ((stdPolyhedron A b).Nonempty →
      ∃ x, IsBasicFeasibleSolution (stdFormSystem A b) x) := by
  sorry
