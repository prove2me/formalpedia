-- Prove2me | Theorems.hex_e5.hex_c3.Thm_ConstOverheadCompile_Main_Supplement_sparse_matching_control
-- name    : ConstOverheadCompile.Main.Supplement.sparse_matching_control
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-07T08:41:22.247349+00:00
-- url     : https://prove2.me/theorems/e5c34321-89b6-5b3b-85e7-911a65c19d14
-- title:
--   Sparse matching control circuit for lossless expanders
-- statement:
--   For a left-degree 13, right-degree 78 bipartite multigraph with 6r left vertices and r right vertices, there is a Boolean circuit of size at most 2520000 r (ceil(log2(6r))+2) that takes a marked subset of the left vertices and outputs edge-selection flags. If every subset of the marked vertices has at least 11 times as many distinct neighbors as vertices, the selected edges form a matching covering precisely the marked vertices. Each round selects the first unique-neighbor port of every eligible marked vertex, removes those vertices from the active set, and accumulates the selected flags.
-- source:
--   Weaker Holmgren–Rothblum multiselection: lossless-expander sparse compaction subroutine

import Mathlib
import Definitions.hex_d0.hex_b4.Def_ConstOverheadCompile_Main_Supplement_AppendixModels
open QAlgorithms ConstOverheadCompile.Main.Supplement.AppendixModels

namespace ConstOverheadCompile.Main.Supplement
theorem sparse_matching_control (r : ℕ) (nbr : Fin (6*r) → Fin 13 → Fin r)
    (hd : ∀ y : Fin r, ((Finset.univ : Finset ((Fin (6*r) × Fin 13))).filter
      (fun f => nbr f.1 f.2 = y)).card = 78) :
    ∃ c : BoolCircuit (6*r) ((6*r)*13), c.size ≤ 2520000*r*(Nat.clog 2 (6*r)+2) ∧
      ∀ x : Qubits (6*r),
      (∀ S : Finset (Fin (6*r)), (∀ a ∈ S, x a = true) →
        11*S.card ≤ (S.biUnion fun i => Finset.univ.image (nbr i)).card) →
      (∀ a, x a = true ↔ ∃ p : Fin 13, c.eval x (finProdFinEquiv (a,p)) = true) ∧
      (∀ e f : (Fin (6*r) × Fin 13), c.eval x (finProdFinEquiv e) = true → c.eval x (finProdFinEquiv f) = true →
        (e.1 = f.1 ∨ nbr e.1 e.2 = nbr f.1 f.2) → e = f) := by sorry
end ConstOverheadCompile.Main.Supplement
