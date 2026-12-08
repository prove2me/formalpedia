-- Prove2me | Theorems.hex_f0.hex_e0.Thm_HKOT23_FiniteDecoder_lowerIntegerTrace
-- name    : HKOT23.FiniteDecoder.lowerIntegerTrace
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-08T18:55:46.006916+00:00
-- url     : https://prove2.me/theorems/f0e09931-bae7-5a31-8ef0-2c35fd17bd26
-- title:
--   Compile a bounded signed integer program with multiple output words
-- statement:
--   Lower a safe signed integer trace into a Boolean gate prefix while preserving the values of all final registers. The gate overhead is quadratic in the word width per emitted instruction.
-- source:
--   Finite arithmetic decoder for Haah et al., https://arxiv.org/abs/2302.14066, Appendix C

import Definitions.hex_6b.hex_d9.Def_Section5Verified_HermiteWordCircuit
import Theorems.hex_ea.hex_4f.Thm_QuantumLTF_Membership_Supplement_qht_arithmetic_word_add
import Theorems.hex_d2.hex_d2.Thm_QuantumLTF_Membership_Supplement_qht_arithmetic_word_div
import Theorems.hex_23.hex_e4.Thm_QuantumLTF_Membership_Supplement_qht_arithmetic_word_other
open QAlgorithms HermiteWordCircuit HermiteWordCircuit.Prefix Section5Verified.HermiteArithmetic

theorem HKOT23.FiniteDecoder.lowerIntegerTrace {n r : ℕ} (hr : 3 ≤ r) (P : Prefix n)
    (zero one : Wire P) (regs : WordState P (r*2)) (code : List Instruction) :
    ∃ (Q : Prefix n) (out : WordState Q (r*2)),
      Q.gates.length ≤ P.gates.length + 64*(r*2+1)^2*code.length ∧
        ∀ x : Qubits n, P.bit x zero = false → P.bit x one = true →
          let u := fun j => signedValue (P.bit x ∘ regs j)
          safe (r*2) u code →
          ∀ j, signedValue (Q.bit x ∘ out j) = run u code j := by sorry
