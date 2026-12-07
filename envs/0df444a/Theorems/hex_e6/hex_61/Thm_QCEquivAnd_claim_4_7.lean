-- Prove2me | Theorems.hex_e6.hex_61.Thm_QCEquivAnd_claim_4_7
-- name    : QCEquivAnd.claim_4_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:12:13.775578+00:00
-- url     : https://prove2.me/theorems/e66133d5-953a-5dc6-9521-2c0d936f472b
-- title:
--   Claim 4.7 — $R^{cc}(f\circ\mathrm{And}_2)=\Omega(\mathrm{MBS}(f))$ and $Q^{cc}=\Omega(\sqrt{\mathrm{MBS}(f)})$
-- statement:
--   There is an absolute constant $c>0$ such that for every $n$ and every $f:\{0,1\}^n\to\{0,1\}$ with $\mathrm{MBS}(f)=k$,
--   $$R^{cc}(f\circ\mathrm{And}_2)\ \ge\ c\,k\qquad\text{and}\qquad Q^{cc}(f\circ\mathrm{And}_2)\ \ge\ c\sqrt k .$$
--
--   Disjoint sensitive 0-blocks embed (unique) set disjointness into $f\circ\mathrm{And}_2$; this is the second ingredient of the improved exponents of Theorem 1.2.
--
--   Differences from the source:
--   - encoding: O(·) / Ω(·) → an explicit constant quantified before n and f (and every other datum); reason: the paper's asymptotic notation is with absolute constants (pp. 3–5, 10, 15–17)
--   - encoding: two Ω-constants → one constant c for both parts; reason: take the minimum of the two constants
--   - encoding: Rcc: public-coin randomized protocols with error ≤ 1/3 → PermInvCC.Rpub: a finite law on public coins and a protocol tree per coin value, leaf label as output; reason: on finite input sets finitely many coin values suffice; the output convention changes the cost by at most one bit, absorbed in the constants
--   - encoding: Qcc: bounded-error quantum communication with unlimited shared entanglement, in the model of [dW02] → PermInvCC.Qstar of the total function: qubit messages alternating between Alice and Bob (messages may be empty), an arbitrary input-independent initial unit vector on finitely many qubits, local unitaries, Bob measures one qubit; error ≤ 1/3 on every input; cost = qubits moved; reason: the standard entanglement-assisted model; empty messages make the fixed alternation general and the deferred-measurement principle covers intermediate measurements
-- source:
--   S. K. Bhattacharya, F. Byramji, A. Chattopadhyay, Y. Dahiya, S. Lovett, Quantum–Classical Equivalence for And-Functions, arXiv:2606.03249v1, p. 17, Claim 4.7

import Mathlib
import Definitions.hex_58.hex_31.Def_QCEquivAnd_Comm
import Definitions.hex_0c.hex_ee.Def_QCEquivAnd_MBS

namespace QCEquivAnd

/-- Claim 4.7 (arXiv:2606.03249v1, p. 17): if `MBS(f) = k` then `Rcc(f ∘ And2) = Ω(k)` and
`Qcc(f ∘ And2) = Ω(√k)`, with one absolute constant `c > 0` for all `n` and `f`. -/
theorem claim_4_7 :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (f : Cube (Fin n) → Bool) (k : ℕ), MBS f = k →
      c * (k : ℝ) ≤ (Rcc (andFun f) : ℝ) ∧ c * Real.sqrt (k : ℝ) ≤ (Qcc (andFun f) : ℝ) := by sorry

end QCEquivAnd
