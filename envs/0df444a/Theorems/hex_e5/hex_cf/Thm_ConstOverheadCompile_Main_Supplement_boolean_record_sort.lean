-- Prove2me | Theorems.hex_e5.hex_cf.Thm_ConstOverheadCompile_Main_Supplement_boolean_record_sort
-- name    : ConstOverheadCompile.Main.Supplement.boolean_record_sort
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-07T18:04:44.961098+00:00
-- url     : https://prove2.me/theorems/e5cfa527-4f47-59e0-9eba-c226b31d4925
-- title:
--   Boolean circuit implementation of sorting records
-- statement:
--   For n binary records of width w and any fixed list of key coordinates, there is a Boolean circuit that sorts the records by the binary number encoded by those coordinates, without changing any record. There is a universal K such that its size is at most K (12 times the number of key coordinates + 1 + 8w) n ceil(log2 n). The output is a permutation of the input records, including all non-key payload fields.
-- source:
--   Weaker Holmgren–Rothblum multiselection: lossless-expander sparse compaction subroutine

import Mathlib
import Definitions.hex_d0.hex_b4.Def_ConstOverheadCompile_Main_Supplement_AppendixModels
open QAlgorithms ConstOverheadCompile.Main.Supplement.AppendixModels

namespace ConstOverheadCompile.Main.Supplement
theorem boolean_record_sort :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ (n w : ℕ) (ks : List (Fin w)),
      ∃ c : BoolCircuit (n*w) (n*w),
        c.size ≤ K*(12*ks.length+1+8*w)*n*(Nat.clog 2 n) ∧
        ∀ x : Qubits (n*w),
          Monotone (fun a : Fin n => ks.foldl (fun r j =>
            2*r+(if c.eval x (finProdFinEquiv (a,j)) then 1 else 0)) (0:ℕ)) ∧
          ∃ e : Equiv.Perm (Fin n), ∀ (a : Fin n) (k : Fin w),
            c.eval x (finProdFinEquiv (a,k)) = x (finProdFinEquiv (e a,k)) := by sorry
end ConstOverheadCompile.Main.Supplement
