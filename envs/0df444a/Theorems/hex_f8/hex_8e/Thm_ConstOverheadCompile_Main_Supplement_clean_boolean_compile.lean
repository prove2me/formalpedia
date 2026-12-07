-- Prove2me | Theorems.hex_f8.hex_8e.Thm_ConstOverheadCompile_Main_Supplement_clean_boolean_compile
-- name    : ConstOverheadCompile.Main.Supplement.clean_boolean_compile
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-07T20:07:36.456396+00:00
-- url     : https://prove2.me/theorems/f88ef601-fcb4-5c3e-9f60-64c4277b24d4
-- title:
--   Clean reversible compilation of Boolean straight-line circuits
-- statement:
--   Every well-formed fanout Boolean circuit with n inputs, m outputs and s gates can be evaluated coherently by a Clifford+T circuit on n+m+s qubits, with the m outputs and s workspace qubits initially zero. The circuit preserves the inputs, writes the Boolean outputs, and returns all s workspace qubits to zero. The number of elementary gates is at most 33(6s+m).
-- source:
--   Reusable compute-copy-uncompute lemma for Lemma 18 and Lemma 13 of Quantum circuit compilation with constant overhead.

import Mathlib
import Definitions.hex_a2.hex_9e.Def_ConstOverheadCompile_Main_GateSets
import Definitions.hex_d0.hex_b4.Def_ConstOverheadCompile_Main_Supplement_AppendixModels
open QAlgorithms ConstOverheadCompile.Main

namespace ConstOverheadCompile.Main.Supplement
open AppendixModels in
theorem clean_boolean_compile {n m : ℕ} (c : BoolCircuit n m) :
    ∃ U : Circuit CliffordT ((n+m)+c.size), U.size ≤ 33*(6*c.size+m) ∧
      ∀ x : Qubits n,
        act U.unitary (inputState (Fin.append x (fun _ : Fin m => false)) c.size) =
          inputState (Fin.append x (c.eval x)) c.size := by sorry
end ConstOverheadCompile.Main.Supplement
