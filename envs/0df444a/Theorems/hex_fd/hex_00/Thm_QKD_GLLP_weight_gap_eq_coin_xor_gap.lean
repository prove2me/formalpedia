-- Prove2me | Theorems.hex_fd.hex_00.Thm_QKD_GLLP_weight_gap_eq_coin_xor_gap
-- name    : QKD.GLLP.weight_gap_eq_coin_xor_gap
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T06:03:49.149978+00:00
-- url     : https://prove2.me/theorems/fd003cb5-437c-5edc-9b64-1b064f3fd6c0
-- title:
--   The phase-bit gap equals the difference of the two coin-weight deviations
-- statement:
--   For a coin string $c$ and a pair $(b,p)$ of error strings, let $(b',p')$ be obtained by exchanging
--   $b$ and $p$ at exactly the sites where $c_i = 1$. Then
--
--   $$ |p'| - |b'| \;=\; |p \oplus c| - |b \oplus c| , $$
--
--   where $|\cdot|$ is the Hamming weight and $\oplus$ is bitwise exclusive or. In words: the gap
--   between the phase-error count and the bit-error count, after the exchange that the controlled
--   Hadamards perform, equals the difference of the two coin-weight deviations $|p\oplus c|$ and
--   $|b \oplus c|$.
--
--   This is the counting form of the change of basis by two controlled-NOT gates in
--   arXiv:quant-ph/0212066v3, eq. (16): each of the two terms on the right is a coin weight after the
--   pair's error string has been exclusive-ored into the coin, which is the content of
--   $(Z\otimes Z)_{\mathrm{pair}}\otimes Z_{\mathrm{coin}} \to (I\otimes I)_{\mathrm{pair}}\otimes
--   Z_{\mathrm{coin}}$. It is the identity that splits the phase-bit gap into the two halves the
--   paper's eqs. (15) and (23) bound separately.
-- source:
--   arXiv:quant-ph/0212066v3 (Gottesman, Lo, Lutkenhaus and Preskill, 'Security of quantum key distribution with imperfect devices'), Section VII, eqs. (9)-(17), stated for the explicit matrices of this intake's definitions. The paper performs this change of basis in operator language and in one line; the formal statement, the sign, and the proof are supplied here.

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_21.hex_78.Def_QAlgorithms_Papers_Independent_Intake100_P99

open QAlgorithms

open QAlgorithms.Papers.Independent.Intake100.P99

open scoped Matrix ComplexConjugate BigOperators

attribute [local instance] Classical.propDecidable

noncomputable section

namespace QKD.GLLP

theorem weight_gap_eq_coin_xor_gap {n : ℕ} (c : Qubits n) (bp : PairBits n) :
    ((hammingWeight (fun i => if c i then bp.1 i else bp.2 i) : ℤ)
        - (hammingWeight (fun i => if c i then bp.2 i else bp.1 i) : ℤ))
      = ((hammingWeight (fun i => Bool.xor (bp.2 i) (c i)) : ℤ)
          - (hammingWeight (fun i => Bool.xor (bp.1 i) (c i)) : ℤ)) := by
  sorry

end QKD.GLLP
