-- Prove2me | Theorems.hex_e3.hex_ee.Thm_HKOT23_FiniteSampler_uniform_synthesis_for_finite_entries
-- name    : HKOT23.FiniteSampler.uniform_synthesis_for_finite_entries
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T16:37:43.669657+00:00
-- url     : https://prove2.me/theorems/e3eeaf07-14fc-56d3-9f03-4f5d9d8ecf64
-- title:
--   Uniform exact circuit synthesis bound on a finite entry set
-- statement:
--   For a fixed wire count and finite set of allowed complex entries, all unitary matrices with entries from the set have a common bound on exact one- and two-wire circuit size.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Theorems.hex_5d.hex_3f.Thm_compiler_exact_circuit_synthesis

set_option autoImplicit false
set_option linter.all false

open QAlgorithms QuantumLTF.Membership Matrix

theorem HKOT23.FiniteSampler.uniform_synthesis_for_finite_entries (n : ℕ) (hn : 1 ≤ n) (F : Finset ℂ) :
    ∃ K : ℕ, ∀ U : Matrix.unitaryGroup (Qubits n) ℂ,
      (∀ i j, U.val i j ∈ F) →
      ∃ C : Circuit gates12 n, C.unitary = U.val ∧ C.size ≤ K := by sorry
