-- Prove2me | Theorems.hex_f4.hex_4e.Thm_HKOT23_FiniteDecoder_reversible_with_distinct_outputs
-- name    : HKOT23.FiniteDecoder.reversible_with_distinct_outputs
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-08T18:58:39.596577+00:00
-- url     : https://prove2.me/theorems/f44ee556-9f2e-5766-aec8-a5dd3d5a9e3a
-- title:
--   Reversible Boolean evaluation with a distinct output register
-- statement:
--   A well-formed Boolean circuit with n input bits, g gates and r output bits can be evaluated reversibly on n + g + r wires using at most 3g + 2r reversible gates. For every computational-basis input and initially zero workspace, the final state is a single computational-basis state. Its designated output register contains the Boolean circuit's r output bits on pairwise distinct wires, even when some Boolean output labels refer to the same wire.
-- source:
--   Standard reversible Boolean simulation and affine copies; used for the finite implementation of Haah et al., https://arxiv.org/abs/2302.14066, Appendix C

import Theorems.hex_98.hex_0c.Thm_section5_boolean_list_compile
import Theorems.hex_85.hex_82.Thm_section5_affine_copy_circuit

set_option autoImplicit false
set_option linter.all false

open QAlgorithms QuantumLTF.Membership Thm410Router

theorem HKOT23.FiniteDecoder.reversible_with_distinct_outputs {n r : ℕ} (C : BoolCircuit n r) (hC : C.WellFormed) :
    ∃ (c : Circuit gatesRev (n+(C.size+r))) (out : Fin r ↪ Fin (n+(C.size+r))),
      c.size ≤ 3*C.size+2*r ∧
      ∀ x : Qubits n, ∃ z : Qubits (n+(C.size+r)),
        act c.unitary (ket (Fin.append x (fun _ : Fin (C.size+r) => false))) = ket z ∧
        ∀ j, z (out j) = C.eval x j := by sorry
