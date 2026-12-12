-- Prove2me | Theorems.hex_f3.hex_aa.Thm_HKOT23_FiniteSampler_compose_seeded_physical_circuits
-- name    : HKOT23.FiniteSampler.compose_seeded_physical_circuits
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-12T17:26:31.793561+00:00
-- url     : https://prove2.me/theorems/f3aafedd-f0c7-5532-ba12-e274104ff123
-- title:
--   Exact composition on a clean seed-controlled subspace
-- statement:
--   A sequence of circuits preserving the seed and clearing the same workspace implements the ordered product of its conditional data matrices. The circuit sizes add.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12

set_option autoImplicit false
set_option linter.all false

open QAlgorithms QuantumLTF.Membership Matrix

open Classical in
theorem HKOT23.FiniteSampler.compose_seeded_physical_circuits (s b a : ℕ)
    (l : List ((Qubits s → Matrix (Qubits b) (Qubits b) ℂ) × Circuit gates12 (s+b+a)))
    (h : ∀ T ∈ l, ∀ (r r' : Qubits s) (x y : Qubits b) (z : Qubits a),
      T.2.unitary (Fin.append (Fin.append r' y) z)
        (Fin.append (Fin.append r x) (fun _ => false)) =
        if r'=r ∧ z=(fun _ => false) then T.1 r y x else 0) :
    ∃ C : Circuit gates12 (s+b+a),
      C.size = (l.map (fun T => T.2.size)).sum ∧
      ∀ (r r' : Qubits s) (x y : Qubits b) (z : Qubits a),
        C.unitary (Fin.append (Fin.append r' y) z)
          (Fin.append (Fin.append r x) (fun _ => false)) =
          if r'=r ∧ z=(fun _ => false)
          then ((l.map (fun (T : (Qubits s → Matrix (Qubits b) (Qubits b) ℂ) × Circuit gates12 (s+b+a)) => T.1 r)).reverse.prod) y x else 0 := by sorry
