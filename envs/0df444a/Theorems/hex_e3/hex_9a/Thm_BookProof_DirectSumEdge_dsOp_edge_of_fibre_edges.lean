-- Prove2me | Theorems.hex_e3.hex_9a.Thm_BookProof_DirectSumEdge_dsOp_edge_of_fibre_edges
-- name    : BookProof.DirectSumEdge.dsOp_edge_of_fibre_edges
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T22:58:42.545528+00:00
-- url     : https://prove2.me/theorems/e39a401a-527a-4271-9cb8-0a89e0778842
-- title:
--   `BookProof.DirectSumEdge.dsOp_edge_of_fibre_edges` (H : ∀ i, D i →ₗ[ℂ] G i) (nu : ℝ) (hedge : ∀ i (u : D i), nu * ‖(u : G i)‖ ^ 2 ≤ quadForm (H i) u) (x : dsCore D) : nu * ‖(x : lp
-- statement:
--   Prove the following Lean 4 theorem from `ChapterDirectSumEdge`.
--
--   `BookProof.DirectSumEdge.dsOp_edge_of_fibre_edges` (H : ∀ i, D i →ₗ[ℂ] G i) (nu : ℝ) (hedge : ∀ i (u : D i), nu * ‖(u : G i)‖ ^ 2 ≤ quadForm (H i) u) (x : dsCore D) : nu * ‖(x : lp G 2)‖ ^ 2 ≤ quadForm (dsOp H) x
--
--   Formalization note: Lean 4 identifier `BookProof.DirectSumEdge.dsOp_edge_of_fibre_edges`.

-- Generated from ChapterDirectSumEdge.lean — theorem BookProof.DirectSumEdge.dsOp_edge_of_fibre_edges
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Mathlib
import Definitions.hex_49.hex_89.Def_ChapterDirectSumEdge
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
open BookProof.DirectSumEsa
open BookProof.DirectSumEdge



open BookProof.FarisLavine BookProof.DirectSumEsa

noncomputable section

variable {ι : Type*} {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
  [∀ i, InnerProductSpace ℂ (G i)] {D : ∀ i, Submodule ℂ (G i)}

theorem BookProof.DirectSumEdge.dsOp_edge_of_fibre_edges (H : ∀ i, D i →ₗ[ℂ] G i) (nu : ℝ)
    (hedge : ∀ i (u : D i), nu * ‖(u : G i)‖ ^ 2 ≤ quadForm (H i) u) (x : dsCore D) :
    nu * ‖(x : lp G 2)‖ ^ 2 ≤ quadForm (dsOp H) x := by sorry
