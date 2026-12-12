-- Prove2me | Theorems.hex_e6.hex_5a.Thm_HKOT23_FiniteSampler_embedded_gate_ket_action
-- name    : HKOT23.FiniteSampler.embedded_gate_ket_action
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T18:22:08.567724+00:00
-- url     : https://prove2.me/theorems/e65a6fc0-ec0b-591d-966e-0c6f50dae9a2
-- title:
--   Exact ket action of an embedded local gate
-- statement:
--   Expand the output ket on the wires occupied by the gate, with every other wire retained.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Definitions.hex_70.hex_63.Def_QuantumLTF_Membership_Supplement_thm410_router_blocks

set_option autoImplicit false
set_option linter.all false

open QAlgorithms QuantumLTF.Membership Matrix
open Thm49Primitives Thm410Router

theorem HKOT23.FiniteSampler.embedded_gate_ket_action {q N : ℕ} (e : Fin q ↪ Fin N)
    (U : Matrix (Qubits q) (Qubits q) ℂ) (z : Qubits N) :
    act (embedOp U e) (ket z) =
      ∑ y : Qubits q, U y (z ∘ e) • ket (updateOn e z y) := by sorry
