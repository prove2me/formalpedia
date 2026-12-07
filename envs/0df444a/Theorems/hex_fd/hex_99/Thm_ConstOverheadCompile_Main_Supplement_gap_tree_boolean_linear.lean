-- Prove2me | Theorems.hex_fd.hex_99.Thm_ConstOverheadCompile_Main_Supplement_gap_tree_boolean_linear
-- name    : ConstOverheadCompile.Main.Supplement.gap_tree_boolean_linear
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-07T20:15:49.747771+00:00
-- url     : https://prove2.me/theorems/fd992a1d-d4e0-514f-a85c-560b62c6a8dd
-- title:
--   Linear-size Boolean circuit for the gap tree (Lemma 18 classical construction)
-- statement:
--   The padded gap tree of Lemma 18 is computable by a Boolean circuit with O(n) gates and O(n) outputs when input length M and n are comparable. The input is k in big-endian binary followed by the M-bit string. The outputs are all node gap fields in the official height-major order.
-- source:
--   Classical part of Lemma 18 of Quantum circuit compilation with constant overhead.

import Mathlib
import Definitions.hex_d0.hex_b4.Def_ConstOverheadCompile_Main_Supplement_AppendixModels
open QAlgorithms ConstOverheadCompile.Main

namespace ConstOverheadCompile.Main.Supplement
open AppendixModels in
theorem gap_tree_boolean_linear :
    ∀ κ : ℕ, 1 ≤ κ → ∃ C : ℕ, ∀ n M : ℕ, 1 ≤ n → 1 ≤ M → n ≤ κ * M → M ≤ κ * n →
      let d := Nat.clog 2 (M + 1)
      ∃ c : BoolCircuit (d+M) (treeWidth M),
        c.size+treeWidth M ≤ C*n ∧
        ∀ k : ℕ, k ≤ M → ∀ s : Qubits M,
          c.eval (Fin.append (natToBits d k) s)=gapTree s k n := by sorry
end ConstOverheadCompile.Main.Supplement
