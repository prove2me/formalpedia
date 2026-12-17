-- Prove2me | Theorems.hex_e8.hex_a4.Thm_KeychainProblem_lemma_5
-- name    : KeychainProblem.lemma_5
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T22:01:03.797492+00:00
-- url     : https://prove2.me/theorems/e8a4b8b3-eaa8-557f-b8c2-1c2dc7a1a519
-- title:
--   Lemma 5 — MWLBM (α, ϵ)-approximation gives a WOBM (α, ϵ)-approximation (corrected: conclusion is an (α, ϵ)-approximation)
-- statement:
--   If there is a polynomial-time $(\alpha,\epsilon)$-approximation for MWLBM, then there is a polynomial-time $(\alpha,\epsilon)$-approximation algorithm for WOBM. WOBM has arbitrary capacities and the benchmark is the Bayes optimal online policy.
--
--   Differences from the source:
--   - correction: … then there is a polynomial time algorithm for the WOBM problem → … then there is a polynomial time (α, ϵ)-approximation algorithm for WOBM; reason: as printed the conclusion is trivially true (the policy that never matches is computed in polynomial time); the proof's weight-preserving bijection (p. 47) and its use in Proposition 7 (p. 48: 'an α-approximation … implies an α-approximation for WOBM') give the (α, ϵ)-approximation
--   - generalization: (α, ϵ) as in Section 1.5 (α ∈ (0, 1], ϵ ≥ 0) → every real α and ϵ; reason: the lemma does not restrict (α, ϵ) and the value-preserving reduction transfers any pair; the source's range is a special case
--   - reading: polynomial time / O(POLY(n, m, |S|)) time (no machine model in the paper) → bit-model polynomial time (published CookPvsNP.PolyTimeComputable) on prefix-free codes in which every size parameter is written in unary and numbers are rationals; reason: the paper never fixes a computational model; one model is fixed for the whole mission and in it polynomial in the code length is polynomial in the paper's parameters
--   - encoding: prior p ∈ Δ(R≥0^{n×m}) over finitely many weight matrices → the support listed as (rational nonnegative weight matrix, positive rational probability) pairs summing to 1; capacities in unary; reason: an algorithm's input is a finite string; the support is given explicitly (G.1: time polynomial in |supp(p)|)
--   - encoding: the algorithm outputs a (deterministic) online policy → the algorithm outputs a finite table of (information set, offline node or none) pairs, executed as in Protocol 3 (a node is chosen only while it has capacity); reason: the paper's representation of deterministic WOBM policies (Appendix G.2)
-- source:
--   Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, The Keychain Problem, arXiv:2509.06187v2, Lemma 5, p. 47

import Mathlib
import Definitions.hex_da.hex_b9.Def_KeychainProblem_Laminar
import Definitions.hex_09.hex_9d.Def_KeychainProblem_WOBM

namespace KeychainProblem

/-- **Lemma 5** (Reduction to MWLBM) (corrected: the conclusion is an `(α, ϵ)`-approximation)
(Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, The Keychain Problem, arXiv:2509.06187v2,
Lemma 5, p. 47). If there is a polynomial time `(α, ϵ)`-approximation for the MWLBM problem,
then there is a polynomial time `(α, ϵ)`-approximation algorithm for the WOBM problem.

**Formalization Note.** As printed the conclusion reads "a polynomial time algorithm for the
WOBM problem", which holds trivially (output the policy that never matches); the proof (the
weight-preserving bijection of p. 47) and its use in Proposition 7 (p. 48: "an α-approximation
for … implies an α-approximation for WOBM") give the `(α, ϵ)`-approximation. The pair `(α, ϵ)` is
any pair of reals (the lemma does not restrict it). WOBM: Bayes optimal online benchmark, general
capacities, deterministic algorithm outputting an executed information-set policy. -/
theorem lemma_5 (α ϵ : ℝ) (h : ∃ A : List Bool → List Bool, MWLBMApproxAlg α ϵ A) :
    ∃ A : List Bool → List Bool, WOBMApproxAlgOn (fun _ => True) α ϵ A := by sorry

end KeychainProblem
