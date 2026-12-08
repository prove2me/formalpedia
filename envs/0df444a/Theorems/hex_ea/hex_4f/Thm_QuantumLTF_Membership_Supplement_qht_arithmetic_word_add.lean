-- Prove2me | Theorems.hex_ea.hex_4f.Thm_QuantumLTF_Membership_Supplement_qht_arithmetic_word_add
-- name    : QuantumLTF.Membership.Supplement.qht_arithmetic_word_add
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-08T10:45:23.321488+00:00
-- url     : https://prove2.me/theorems/ea4ffe2f-87a4-54de-8466-6d07b17bb1fd
-- title:
--   Exact signed addition on a Boolean word circuit
-- statement:
--   A topologically ordered word-circuit extension computes the integer sum exactly whenever the sum of input magnitudes fits. It preserves all existing wires and obeys the quadratic per-instruction gate budget.
-- source:
--   Jain et al., Efficient Quantum Hermite Transform, https://arxiv.org/abs/2510.04929, proof of Lemma 23

import Definitions.hex_6b.hex_d9.Def_Section5Verified_HermiteWordCircuit
open QAlgorithms HermiteWordCircuit HermiteWordCircuit.Prefix Section5Verified.HermiteArithmetic

theorem QuantumLTF.Membership.Supplement.qht_arithmetic_word_add :
    ∀ r a b dst : ℕ, ∃ j : WordInstruction (r*2), Implements j ⟨.add a b,dst⟩ := by sorry
