-- Prove2me | Theorems.hex_f0.hex_ca.Thm_QuantumLTF_Membership_Supplement_clean_three_query_amplitudes
-- name    : QuantumLTF.Membership.Supplement.clean_three_query_amplitudes
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T00:49:01.210419+00:00
-- url     : https://prove2.me/theorems/f0ca642a-2ce3-567c-a71a-b6f8262f934f
-- title:
--   Amplitude factorization for three clean disjoint oracle queries
-- statement:
--   If three pairwise disjoint query registers are initially zero, applying a quantum-example oracle once to each yields a product of the three exact example amplitudes times the original amplitude evaluated with the query-register bits set to zero.
-- source:
--   Physical and arithmetic implementation of the finite tomography protocol in https://arxiv.org/abs/2302.14066, Appendix C

import Mathlib
import Definitions.hex_70.hex_63.Def_QuantumLTF_Membership_Supplement_thm410_router_blocks
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex

set_option autoImplicit false
set_option linter.all false

open QAlgorithms QuantumLTF.Example Thm410Router

theorem QuantumLTF.Membership.Supplement.clean_three_query_amplitudes {n q m : ℕ} (w : EuclideanSpace ℝ (Fin n))
    (U : Matrix (Qubits (n*q+1)) (Qubits (n*q+1)) ℂ) (hU : IsQEX (q:=q) w U)
    (e : Fin 3 → Fin (n*q+1) ↪ Fin m)
    (hdisj : ∀ j k, j ≠ k → ∀ i, e j i ∉ Set.range (e k))
    (ψ : EuclideanSpace ℂ (Qubits m))
    (hzero : ∀ y j, y ∘ e j ≠ (fun _ => false) → ψ y = 0) (y : Qubits m) :
    act (embedOp U (e 2) * embedOp U (e 1) * embedOp U (e 0)) ψ y =
      (∏ j, qexKet (q:=q) w (y ∘ e j)) *
        ψ (updateOn (e 0) (updateOn (e 1) (updateOn (e 2) y (fun _ => false)) (fun _ => false))
          (fun _ => false)) := by sorry
