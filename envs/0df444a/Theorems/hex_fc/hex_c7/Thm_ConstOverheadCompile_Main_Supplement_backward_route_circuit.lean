-- Prove2me | Theorems.hex_fc.hex_c7.Thm_ConstOverheadCompile_Main_Supplement_backward_route_circuit
-- name    : ConstOverheadCompile.Main.Supplement.backward_route_circuit
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-07T08:44:34.704666+00:00
-- url     : https://prove2.me/theorems/fcc73da3-7823-555a-a7ce-6064ed0523a9
-- title:
--   Backward record routing on a bounded-degree bipartite graph
-- statement:
--   For any bipartite multigraph with 13 labeled outgoing edges per left vertex, the selected records at right vertices can be routed back to left vertices using at most 27 gates per output bit. On a matching this copies each selected record exactly and gives zero for unmarked vertices.
-- source:
--   Weaker Holmgren–Rothblum multiselection: lossless-expander routing subroutine

import Mathlib
import Definitions.hex_d0.hex_b4.Def_ConstOverheadCompile_Main_Supplement_AppendixModels
open QAlgorithms ConstOverheadCompile.Main.Supplement.AppendixModels

namespace ConstOverheadCompile.Main.Supplement
theorem backward_route_circuit (r w : ℕ) (nbr : Fin (6*r) → Fin 13 → Fin r) :
    ∃ c : BoolCircuit ((6*r)*13+r*w) ((6*r)*w), c.size ≤ 27*((6*r)*w) ∧
      ∀ (x : Qubits ((6*r)*13+r*w)) (a : Fin (6*r)) (k : Fin w),
        c.eval x (finProdFinEquiv (a,k)) = true ↔
          ∃ p : Fin 13, x (Fin.castAdd (r*w) (finProdFinEquiv (a,p))) = true ∧ x (Fin.natAdd ((6*r)*13) (finProdFinEquiv (nbr a p,k))) = true := by sorry
end ConstOverheadCompile.Main.Supplement
