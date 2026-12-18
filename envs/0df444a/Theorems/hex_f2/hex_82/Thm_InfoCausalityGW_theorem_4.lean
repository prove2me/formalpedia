-- Prove2me | Theorems.hex_f2.hex_82.Thm_InfoCausalityGW_theorem_4
-- name    : InfoCausalityGW.theorem_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:40.979473+00:00
-- url     : https://prove2.me/theorems/f282c29d-91a7-591e-bb03-35498592c5e2
-- title:
--   Theorem 4 — IC for every adaptive protocol with independent resources from S(3,2)
-- statement:
--   Let $P_1,\dots,P_c\in S(3,2):=\operatorname{conv}(L(3,2)\cup\{P^*\})$ (65). Then for every database length $n$ and every adaptive protocol using the independent resources $P_1,\dots,P_c$, information causality holds: $\sum_{s=0}^{n-1}I(R_s:G_s|R_{<s})\le I(R,X,A:M')$ (66). The same is true with $(M',G_s)$ in place of $G_s$.
--
--   Differences from the source:
--   - encoding: every (possibly probabilistic) protocol with message M a function of (R, X, A) and a noisy channel to M' ∈ [d'] → Protocol: independent finite mixtures of deterministic strategies for Alice and for Bob (with guesses), message m = enc(r, x, a) ∈ Fin d with x Alice's chronological record, channel W(m'|m); reason: by Kuhn's theorem (perfect recall) mixtures give exactly the laws of randomized local maps; a randomized encoder is absorbed into the channel; shared randomness is a resource, as on p. 2
--   - encoding: Shannon entropies and mutual informations (base unspecified) → base-2 logarithms (published FuchsVdGraaf.entropy); reason: every inequality of the statement is homogeneous in the logarithm; same instances
--   - encoding: marginals pA(a|x), pB(b|y) → margA / margB: averages over the other party's input of the summed table; reason: equal to the marginals for non-signalling behaviours, the only ones the statement uses
--   - encoding: R_{<s} = (R_0, …, R_{s−1}) → prefixOf r s: the database vector with the entries of index ≥ s erased; reason: in bijection with (R_0, …, R_{s−1}); same entropies
--   - encoding: I(R_s : G_s) := I(R_s : G | S = s), S uniform and independent → each term computed in the law of Bob's question s; reason: the paper's definition; the law of S plays no role
-- source:
--   arXiv:2610.06604v1, Theorem 4, p. 11

import Mathlib
import Definitions.hex_fc.hex_1a.Def_InfoCausalityGW_IC
import Definitions.hex_e2.hex_c0.Def_InfoCausalityGW_Examples

namespace InfoCausalityGW

open scoped BigOperators
open Classical

/-- **Theorem 4** (arXiv:2610.06604v1, p. 11). Let `P_1, …, P_c ∈ S(3,2) := conv(L(3,2) ∪ {P*})`
(65). Then for every database length `n` and every adaptive protocol using the independent
resources `P_1, …, P_c`, `∑_{s=0}^{n−1} I(R_s : G_s | R_{<s}) ≤ I(R, X, A : M')` (66); the same is
true with `(M', G_s)` in place of `G_s`. -/
theorem theorem_4 (c : ℕ) (boxes : Fin c → Behavior (Fin 3) (Fin 3) (Fin 2) (Fin 2))
    (hboxes : ∀ i, boxes i ∈ S32) (n : ℕ) :
    SatisfiesIC n boxes ∧ SatisfiesIC_MG n boxes := by sorry

end InfoCausalityGW
