-- Prove2me | Theorems.hex_e9.hex_76.Thm_InfoCausalityGW_theorem_1
-- name    : InfoCausalityGW.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:41.833906+00:00
-- url     : https://prove2.me/theorems/e97605df-271f-5dfe-8a93-e523042b58d3
-- title:
--   Theorem 1 — GW_n satisfies IC for n + 1 correlated entries; GW_n ⊆ IC_{n+1}
-- statement:
--   For all $n\ge1$, any correlation in $GW_n$ satisfies information causality for $n+1$ correlated database entries:
--   $$\sum_{s=0}^nI(R_s:G_s|R_{<s})\le I(R,A:M')\quad(36)$$
--   for every deterministic adaptive protocol, and this holds for any finite number $c$ of independent (possibly different) $GW_n$ behaviours. In particular, $GW_n\subseteq IC_{n+1}$.
--
--   Differences from the source:
--   - reading: right-hand side I(R, A : M') (Eqs. (36), (53), (60)) → stated for deterministic protocols (SatisfiesIC_det, DetProtocol, SingleProtocol); reason: the paper derives these from the deterministic reduction (Sec. III C, (21)); for randomized protocols the right side must be I(R, X, A : M') (a private coin X with a PR box breaks I(R, A : M'))
--   - encoding: deterministic adaptive protocol (Eqs. (19)-(20), (61)) with channel p(m'|r,a) → DetProtocol: decision trees (list of past outcomes ↦ next box and input) for Alice (per r) and Bob (per s, m'), each box measured once, guess f_G(s, m', b), stochastic chan r a m'; law (61); right side computed in Alice's side law p(r) p(m'|r,a) ∏ pA(a_j|x_j); reason: Eq. (20) choices are functions of the outcomes so far; measuring an unused box and ignoring it is no restriction; Alice's side law is the marginal of (61) for non-signalling boxes
--   - reading: P ∈ IC_n: copies of P satisfy Eq. (2), Σ_s I(R_s : G_s) ≤ I(R, X, A : M'), independent uniform database → the correlated-input form (22) Σ_s I(R_s : G_s | R_{<s}) ≤ I(R, X, A : M') for every database law, general protocols; reason: Sec. IV: "by the IC inequality we will refer to Eq. (22)"; for independent entries it implies Eq. (2), so the Lean membership is the paper's (stronger) reading
--   - encoding: every (possibly probabilistic) protocol with message M a function of (R, X, A) and a noisy channel to M' ∈ [d'] → Protocol: independent finite mixtures of deterministic strategies for Alice and for Bob (with guesses), message m = enc(r, x, a) ∈ Fin d with x Alice's chronological record, channel W(m'|m); reason: by Kuhn's theorem (perfect recall) mixtures give exactly the laws of randomized local maps; a randomized encoder is absorbed into the channel; shared randomness is a resource, as on p. 2
--   - generalization: the (m, m, d, d) Bell scenario (p. 2; restricted "for ease of presentation", p. 3) → any finite scenario (IA, IB, OA, OB), allowing mA ≠ mB and dA ≠ dB; reason: specializes to the source with IA = IB = Fin m, OA = OB = Fin d; the paper notes the results should hold in every (mA, mB, dA, dB) scenario (p. 3)
--   - encoding: a Bell scenario with inputs [m] and outputs [d] → arbitrary finite types IA, IB, OA, OB, each nonempty (Nonempty instances); reason: [m], [d] with m, d ≥ 1; a scenario without inputs or outputs has no measurements; only these empty degenerate scenarios are excluded
--   - encoding: Shannon entropies and mutual informations (base unspecified) → base-2 logarithms (published FuchsVdGraaf.entropy); reason: every inequality of the statement is homogeneous in the logarithm; same instances
--   - encoding: marginals pA(a|x), pB(b|y) → margA / margB: averages over the other party's input of the summed table; reason: equal to the marginals for non-signalling behaviours, the only ones the statement uses
--   - encoding: R_{<s} = (R_0, …, R_{s−1}) → prefixOf r s: the database vector with the entries of index ≥ s erased; reason: in bijection with (R_0, …, R_{s−1}); same entropies
--   - encoding: I(R_s : G_s) := I(R_s : G | S = s), S uniform and independent → each term computed in the law of Bob's question s; reason: the paper's definition; the law of S plays no role
-- source:
--   arXiv:2610.06604v1, Theorem 1, p. 7

import Mathlib
import Definitions.hex_cb.hex_da.Def_InfoCausalityGW_Ghostworld
import Definitions.hex_fc.hex_1a.Def_InfoCausalityGW_IC

namespace InfoCausalityGW

open scoped BigOperators
open Classical

/-- **Theorem 1** (arXiv:2610.06604v1, p. 7). For all `n ≥ 1`, any correlation in `GW_n` satisfies
information causality for `n + 1` correlated database entries:
`∑_{s=0}^{n} I(R_s : G_s | R_{<s}) ≤ I(R, A : M')` (36) for every deterministic protocol, and this
holds for any finite number `c` of independent `GW_n` behaviours. In particular,
`GW_n ⊆ IC_{n+1}`. -/
theorem theorem_1 {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
    [Nonempty IA] [Nonempty IB] [Nonempty OA] [Nonempty OB] :
    (∀ n : ℕ, 1 ≤ n → ∀ (c : ℕ) (boxes : Fin c → Behavior IA IB OA OB),
      (∀ i, boxes i ∈ (GW n : Set (Behavior IA IB OA OB))) → SatisfiesIC_det (n + 1) boxes) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ P ∈ (GW n : Set (Behavior IA IB OA OB)), InIC (n + 1) P) := by sorry

end InfoCausalityGW
