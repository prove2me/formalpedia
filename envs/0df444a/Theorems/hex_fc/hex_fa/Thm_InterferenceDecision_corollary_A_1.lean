-- Prove2me | Theorems.hex_fc.hex_fa.Thm_InterferenceDecision_corollary_A_1
-- name    : InterferenceDecision.corollary_A_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:00.913191+00:00
-- url     : https://prove2.me/theorems/fcfa26d4-a2d6-50f3-a060-c7e9c26c8e3b
-- title:
--   Corollary A.1 — Markov-chain A/A experiment: FPP_N → α (corrected: |T̂_N| in (37) and V > 0)
-- statement:
--   In an A/A experiment of Markov chains ($P$ irreducible on a finite set, reward $g$, a fixed initial distribution), suppose $0<a<1$, $\alpha\in(0,1)$ and $V>0$ (34). Then $FPP_N=P(|\hat T_N|>\Phi_{\alpha/2})\to\alpha$ as $N\to\infty$.
--
--   Differences from the source:
--   - encoding: an A/A experiment of Markov chains: P(·,·|0) = P(·,·|1) = P irreducible, g(x,0) = g(x,1) = g(x) → MarkovAB.ofAA P g with P stochastic and irreducible on a nonempty finite S; reason: Appendix A.2, p. 50
--   - encoding: the chain X_1, X_2, … with i.i.d. Bernoulli(a) assignments (Appendix A.1) → the law of (X_i, Z_i)_{i≤N}: μ(x_1) Π a^{Z_i}(1−a)^{1−Z_i} Π P(x_i, x_{i+1}|Z_i); reason: same finite-dimensional laws; every statistic is a function of (X_i, Z_i)_{i≤N}
--   - reading: "regardless of the initial distribution" → every probability vector μ on S; reason: as printed
--   - encoding: ĜTE_N, V̂ar_N, T̂_N undefined when N_1 ≤ 1 or N_0 ≤ 1 (p. 12) → value 0 there (Lean's x/0 = 0); reason: the event has probability a^N + (1−a)^N + N(a(1−a)^{N−1} + a^{N−1}(1−a)) → 0, so no limit changes
--   - encoding: ⇒ and →p as N → ∞; N(0, v) → ConvInLaw (E_N[h(f_N)] → ∫ h dN(0,v) for every bounded continuous h) and ConvInProb (P_N(|f_N − c| > ε) → 0 for every ε > 0) over the finite law of the first N observations; N(0, v) = gaussianReal 0 v; reason: the definitions of convergence in distribution and in probability; N(0,0) is the Dirac mass
--   - correction: FPP_N = P(T̂_N > Φ_{α/2} | H̃0) (37) → P(|T̂_N| > Φ_{α/2}); reason: typo: (37) is the false positive probability of the decision rule (15), which rejects iff |T̂_N| > Φ_{α/2}; (16) writes the same expression with |·|
--   - correction: no condition on g → V > 0 (g not constant); reason: for constant g, T̂_N = 0 and FPP_N = 0, which does not tend to α. Excluded: constant rewards
--   - reading: α the desired false positive probability → 0 < α < 1; reason: Φ_{α/2} is defined for α/2 ∈ (0,1/2)
-- source:
--   R. Johari, H. Li, A. Murthy, G. Y. Weintraub, When Does Interference Matter? Decision-Making in Platform Experiments, arXiv:2410.06580v4, Corollary A.1, p. 51

import Mathlib
import Definitions.hex_99.hex_a6.Def_InterferenceDecision_MarkovAB

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace InterferenceDecision

/-- **Corollary A.1** (arXiv:2410.06580v4, Corollary A.1, p. 51; corrected). Suppose `0 < a < 1`.
Then for an A/A experiment (`P` irreducible, reward `g`, a fixed initial distribution `μ`), as
`N → ∞`, `FPP_N → α`, where `FPP_N = P(|T̂_N| > Φ_{α/2})` is (37) with the absolute value of the
decision rule (15), `α ∈ (0, 1)`, and `V > 0` of (34) (`g` not constant; printed without it). -/
theorem corollary_A_1 {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] (P : Matrix S S ℝ) (g : S → ℝ)
    (hP : IsStochastic P) (hirr : IsIrreducible P) (a α : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hα0 : 0 < α) (hα1 : α < 1) (μ : S → ℝ) (hμ : IsProbVec μ) (hV : 0 < aaMarkovV P g) :
    Tendsto (fun N => aaMarkovFPP P g a α μ N) atTop (𝓝 α) := by sorry

end InterferenceDecision
