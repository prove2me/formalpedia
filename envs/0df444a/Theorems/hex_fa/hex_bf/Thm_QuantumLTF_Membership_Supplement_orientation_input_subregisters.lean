-- Prove2me | Theorems.hex_fa.hex_bf.Thm_QuantumLTF_Membership_Supplement_orientation_input_subregisters
-- name    : QuantumLTF.Membership.Supplement.orientation_input_subregisters
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T01:27:40.508421+00:00
-- url     : https://prove2.me/theorems/fabfabc8-d789-5d78-8de8-49ba79c2f99f
-- title:
--   Disjoint physical estimate and query subregisters for orientation
-- statement:
--   The orientation wire layout provides three disjoint query registers plus the estimate register. The estimate words agree with the signed fixed-point decoder, and all unused orientation data wires must be zero for the required input state.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Definitions.hex_79.hex_81.Def_Section5Verified_Section5OrientationLayout
open QAlgorithms QuantumLTF.Membership QuantumLTF.Example Section5OrientationLayout

open Classical in
theorem QuantumLTF.Membership.Supplement.orientation_input_subregisters (n q a total : ℕ) (place : Fin (width n q a) ↪ Fin total) :
    ∃ (dst : Fin (n*(a+1)) ↪ Fin total)
      (query : Fin 3 → Fin (n*q+1) ↪ Fin total),
      (∀ k j, dst k ∉ Set.range (query j)) ∧
      (∀ j k, j ≠ k → ∀ i, query j i ∉ Set.range (query k)) ∧
      (∀ k, dst k ∈ Set.range place) ∧
      (∀ j k, query j k ∈ Set.range place) ∧
      ∀ z : Qubits total,
        let rw := split n q a (z ∘ place)
        let x : Fin n → Qubits (a+1) := fun i k => z (dst (finProdFinEquiv (i,k.rev)))
        (rw.1 = estimateBits x ↔
          ∀ d : DataWire n a, (∀ i k, d ≠ .estimate i k) → z (place (code n q a (.inl d))) = false) ∧
        rw.2 = (z ∘ query 0,z ∘ query 1,z ∘ query 2) ∧
        ∀ f, estimateVector f x = WithLp.toLp 2 (fun i => fpVal (a+1) f
          (fun k => z (dst (finProdFinEquiv (i,k))))) := by sorry
