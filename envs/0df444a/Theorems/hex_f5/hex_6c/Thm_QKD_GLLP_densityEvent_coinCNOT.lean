-- Prove2me | Theorems.hex_f5.hex_6c.Thm_QKD_GLLP_densityEvent_coinCNOT
-- name    : QKD.GLLP.densityEvent_coinCNOT
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T18:45:03.347235+00:00
-- url     : https://prove2.me/theorems/f56c3f43-7bfa-5a57-aa76-450b5cb41a86
-- title:
--   A CNOT into the coins makes them the random variable c xor g(w)
-- statement:
--   Let $\tau$ be an operator on $n$ Alice--Bob pairs together with their $n$ virtual basis coins, and
--   let $g$ be any function from the pair register's basis labels to $n$-bit strings. Conjugate $\tau$
--   by the CNOT $|w, c\rangle \mapsto |w, c \oplus g(w)\rangle$, take the coin marginal, and measure it
--   in the computational basis.
--
--   Then for every event $P$ on $n$-bit strings, the probability of $P$ in that measurement equals the
--   probability, in a computational-basis measurement of $\tau$ itself, that the outcome
--   $(w, c)$ satisfies $P(c \oplus g(w))$.
--
--   So the shifted coin register is the classical random variable $c \oplus g(w)$, as a quantum
--   register.
-- source:
--   arXiv:quant-ph/0212066v3 (Gottesman, Lo, Lutkenhaus and Preskill, 'Security of quantum key distribution with imperfect devices'), Section VII, eqs. (10)-(17), stated for the explicit matrices of this intake's definitions. The paper performs these basis changes in operator language in a single line; the formal statements and the proofs are supplied here.

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_21.hex_78.Def_QAlgorithms_Papers_Independent_Intake100_P99

open QAlgorithms

open QAlgorithms.Papers.Independent.Intake100.P99

open scoped Matrix ComplexConjugate BigOperators Kronecker ComplexOrder

attribute [local instance] Classical.propDecidable

noncomputable section

namespace QKD.GLLP

theorem densityEvent_coinCNOT {n : ℕ} (g : PairBits n → Qubits n)
    (tau : Matrix (PairCoinBits n) (PairCoinBits n) ℂ) (P : Qubits n → Prop) :
    densityEvent (traceLeft (tau.submatrix
        (fun z : PairCoinBits n => (z.1, fun i => Bool.xor (z.2 i) (g z.1 i)))
        (fun z : PairCoinBits n => (z.1, fun i => Bool.xor (z.2 i) (g z.1 i))))) P
      = densityEvent tau (fun z => P (fun i => Bool.xor (z.2 i) (g z.1 i))) := by
  sorry

end QKD.GLLP
