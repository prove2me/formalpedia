-- Prove2me | Theorems.hex_e4.hex_5c.Thm_FoxmanQFT_theorem_6_12
-- name    : FoxmanQFT.theorem_6_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:21:10.811016+00:00
-- url     : https://prove2.me/theorems/e45c6846-cd95-5ebf-a0ae-58a47fdd196f
-- title:
--   Theorem 6.12 — efficient quantum Fourier transforms for $B_n(d)$, $B_{r,s}(d)$, $P_n(d)$
-- statement:
--   Let $A\in\{B_n(d),B_{r,s}(d),P_n(d)\}$ ($n=r+s$, $r\le s$, for the walled Brauer algebra) with $d$ in the semisimple range. The Fourier transform $\mathrm{FT}_A$ of Definition 3.1, from the scaled diagram basis (4.10) to the subalgebra adapted basis of Section 5.3 in the orthogonal form of Section 5.4 (with the labels of Theorems 4.12–4.15 and, for $B_n(d)$ and $P_n(d)$, the signs of Appendix D), can be implemented on a quantum computer up to operator norm error
--   $$O\big(\mathrm{poly}(|A|)\cdot(d^{-1/2}+\varepsilon)\big)\qquad\text{(6.82)}$$
--   by circuits with gate complexity
--   $$\tilde O\big(n^{15/2}(\sqrt n+\log d+\log(1/\varepsilon))\big)\ \text{for }B_n(d),\,B_{r,s}(d)\qquad\text{(6.83)},\qquad \tilde O\big(n^{15/2}(n+\log d+\log(1/\varepsilon))\big)\ \text{for }P_n(d)\qquad\text{(6.84)}.$$
--
--   Precisely: there are absolute constants $C,k$ such that for all such $A$ and $0<\varepsilon\le1$ there is a circuit of at most $Cf\log(2+f)^k$ one- and two-qubit gates ($f$ the expression inside $\tilde O$) with $\|UJ_{\mathrm{in}}-J_{\mathrm{out}}\mathrm{FT}_A\|_\infty\le C|A|^k(d^{-1/2}+\varepsilon)$, where $J_{\mathrm{in}}$ stores a basis element by the bit string of its diagram and $J_{\mathrm{out}}$ stores $|\rho,P,Q\rangle$ by the bit strings of the paths $P,Q$, all other qubits being $|0\rangle$.
--
--   For the walled Brauer algebra the paper does not determine the phases of the orthogonal form along its chain (5.24) (Appendix D.2 transplants formulas written for another chain), so for $B_{r,s}(d)$ the statement asserts the circuit for some orthogonal-form adapted basis along (5.24) with the labels of Theorem 4.15, fixed before $\varepsilon$.
--
--   For $d\gg\mathrm{poly}(|A|)$ this is a polynomial-size circuit for a Fourier transform of an algebra of super-exponential dimension.
--
--   Differences from the source:
--   - reading: the subalgebra adapted basis of Section 5.3 in the orthogonal form of Section 5.4, with the matrix entries of Appendix D → for B_n(d), P_n(d), P_{n−1/2}(d): every adapted (GTSystem) basis that is in the orthogonal form, carries the labels of Thms 4.12–4.15 (`…Pin`) and has the Appendix-D signs (`BrauerSign`, `PartitionSign`); reason: Section 5.4 fixes the path vectors only up to a phase per Bratteli edge; the sign predicates encode the nonnegative entries (D.2), (D.7), those of Lemma D.5 and the swap entries of (D.52) on two-box squares, and they fix every phase the Fourier transform sees (MODERATION_NOTES.md, Conventions 2)
--   - reading: quantum circuits, gate complexity, `implemented to operator norm error` (no model fixed, p. 14, p. 36) → circuits of arbitrary one- and two-qubit unitary gates; gate complexity = number of gates; |σ,P,Q⟩ stored by the bit strings of P and Q, all other qubits |0⟩ before and after; `implemented to error η` = ‖U J_in − J_out X‖_∞ ≤ η; reason: the cost model of the captain brief; arbitrary two-qubit gates make the log(1/ε) dependence meaningful
--   - reading: Õ(f), hiding polylog(n), poly log log d, poly log log(1/ε) (p. 36) → C·f·log(2+f)^k with absolute C, k quantified before every parameter; reason: explicit form of the paper's soft-O; log(2+f)^k dominates the hidden factors
--   - reading: O(poly(|A|)·x) → C·|A|^k·x with absolute C, k quantified before n, r, s, d, ε; reason: explicit constants, uniform over the families as the paper's O(·) is
--   - encoding: B_{r,s}(d), n = r + s → r ≤ s; reason: the paper's own WLOG for the chain (5.24), p. 35
--   - encoding: d^{−1/2} at d = 0 (possible only for B_{0,0}, B_{0,1}, which are one-dimensional) → 1/√0 = 0 in Lean; reason: the claim is then stronger and still holds: the algebra is ℂ and FT_A is exact
--   - reading: FT_{B_{r,s}(d)} in the paper's orthogonal form along (5.24), with the matrix entries (D.12)–(D.15) → FT in some orthogonal-form adapted basis along (5.24) with the labels of Thm 4.15 (`IsWalledOrthoBasis`), chosen before ε; reason: the paper does not determine the phases of that basis: Appendix D.2 (p. 60) applies (D.12)–(D.15), written in [GBO23] for the chain (D.10) where s_i and e_r act between consecutive levels, to the chain (5.24), where the swaps of two left or two right columns and e_r do not; the claim over every basis of the class is not the paper's (a poly-size circuit cannot produce arbitrary edge phases), so the circuit is asserted for one basis of the class
-- source:
--   Foxman, Nehoran, Ding, Efficient Quantum Fourier Transforms For Semisimple Algebras, arXiv:2605.05337v2, Theorem 6.12, p. 52

import Definitions.hex_e3.hex_6b.Def_FoxmanQFT_Section6

namespace FoxmanQFT

open SemisimpleQFT Matrix

/-- Theorem 6.12 (arXiv:2605.05337v2, p. 52). Let `A ∈ {B_n(d), B_{r,s}(d), P_n(d)}` (`n = r + s`,
`r ≤ s` for the walled Brauer algebra; `d` in the semisimple range of Theorems 4.12–4.15). The
Fourier transform `FT_A` (Definition 3.1), from the scaled diagram basis `B(A)` (4.10) to the
subalgebra adapted basis of Section 5.3 in the orthogonal form of Section 5.4 (with the labels of
Theorems 4.12–4.15 and the signs of Appendix D; for `B_{r,s}(d)`, whose orthogonal-form phases
along the chain (5.24) the paper does not fix, for some orthogonal-form adapted basis with the
labels of Theorem 4.15, chosen independently of `ε`), can be implemented on a quantum computer up to
operator norm error `O(poly(|A|) (d^{-1/2} + ε))` (6.82) by quantum circuits with gate complexity
`Õ(n^{15/2} (√n + log d + log(1/ε)))` for `B_n(d)` and `B_{r,s}(d)` (6.83) and
`Õ(n^{15/2} (n + log d + log(1/ε)))` for `P_n(d)` (6.84).

Precisely: there are absolute constants `C, k` such that for all such `A` and every `0 < ε ≤ 1`
there is a circuit of at most `C f log(2 + f)^k` one- and two-qubit unitary gates (`f` the expression
inside `Õ`) with `‖U J_in - J_out FT_A‖_∞ ≤ C |A|^k (d^{-1/2} + ε)`, where `J_in` stores a basis
element by the bit string of its diagram and `J_out` stores `|ρ, P, Q⟩` by the bit strings of the
Bratteli paths `P, Q`, all other qubits being `|0⟩` before and after. -/
theorem theorem_6_12 :
    ∃ (C : ℝ) (k : ℕ),
      (∀ (n d : ℕ) (ε : ℝ), n < d → 0 < ε → ε ≤ 1 →
        ∀ G : ChainGT (n) (brauerLevel n) d (brauerBratteli n), IsPaperBasisBrauer G →
        ∃ (w : ℕ) (c : QAlgorithms.Circuit localGates w),
          (c.size : ℝ) ≤ softO C k ((n : ℝ) ^ ((15 : ℝ) / 2) * (Real.sqrt n + Real.log d + Real.log (1 / ε))) ∧
          Implements w c (fun D : brauerLevel n (n) => diagramBits D.1)
            (fourierBits shapeBits G.top) (G.top.FT (diagBasis (brauerLevel n (n)) d))
            (C * (Nat.card (brauerLevel n (n)) : ℝ) ^ k * (1 / Real.sqrt d + ε))) ∧
      (∀ (r s d : ℕ), r ≤ s → r + s < d + 2 →
        ∃ G : ChainGT (r + s) (walledLevel r (r + s)) d (walledBratteli r (r + s)), IsWalledOrthoBasis G ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ (w : ℕ) (c : QAlgorithms.Circuit localGates w),
          (c.size : ℝ) ≤ softO C k (((r + s : ℕ) : ℝ) ^ ((15 : ℝ) / 2) * (Real.sqrt ((r + s : ℕ) : ℝ) + Real.log d + Real.log (1 / ε))) ∧
          Implements w c (fun D : walledLevel r (r + s) (r + s) => diagramBits D.1)
            (fourierBits pairBits G.top) (G.top.FT (diagBasis (walledLevel r (r + s) (r + s)) d))
            (C * (Nat.card (walledLevel r (r + s) (r + s)) : ℝ) ^ k * (1 / Real.sqrt d + ε))) ∧
      (∀ (n d : ℕ) (ε : ℝ), 2 * n < d + 2 → 0 < ε → ε ≤ 1 →
        ∀ G : ChainGT (2 * n) (partitionLevel n) d (partitionBratteli n), IsPaperBasisPartition G →
        ∃ (w : ℕ) (c : QAlgorithms.Circuit localGates w),
          (c.size : ℝ) ≤ softO C k ((n : ℝ) ^ ((15 : ℝ) / 2) * ((n : ℝ) + Real.log d + Real.log (1 / ε))) ∧
          Implements w c (fun D : partitionLevel n (2 * n) => diagramBits D.1)
            (fourierBits shapeBits G.top) (G.top.FT (diagBasis (partitionLevel n (2 * n)) d))
            (C * (Nat.card (partitionLevel n (2 * n)) : ℝ) ^ k * (1 / Real.sqrt d + ε))) := by sorry

end FoxmanQFT
