-- Prove2me | Theorems.hex_f7.hex_e0.Thm_QuditUnruh_theorem_14
-- name    : QuditUnruh.theorem_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:11:00.909223+00:00
-- url     : https://prove2.me/theorems/f7e03d80-e5ba-536e-8256-4e583224895a
-- title:
--   Theorem 14 — the quantum dynamic (CQE) capacity region of the qudit Unruh channel and its CQ and CE trade-off curves
-- statement:
--   For $d\ge2$ and $z\in[0,1)$, the series below converge for every $\mu\in\Delta_d$, and:
--
--   1. the CQE capacity region (15) of the qudit Unruh channel $\mathcal N_{d,z}$ is the convex hull of the union over $\mu\in\Delta_d$ of the regions
--   $$C+2Q\le-\sum_i\mu_i\log\mu_i+\sum_{k\ge1}p_k(z)\big(H(B)_{\rho_k}-H(E|X)_{\rho_k}\big),\quad Q+E\le\sum_{k\ge1}p_k(z)\big(H(B|X)_{\rho_k}-H(E|X)_{\rho_k}\big),\quad C+Q+E\le\sum_{k\ge1}p_k(z)\big(H(B)_{\rho_k}-H(E|X)_{\rho_k}\big);$$
--   2. its CQ region (10) is the set of $(C,Q)\ge0$ dominated by a point of the convex hull of the points (71), $\big(\sum_kp_k(z)(H(B)_{\rho_k}-H(B|X)_{\rho_k}),\ \sum_kp_k(z)(H(B|X)_{\rho_k}-H(E|X)_{\rho_k})\big)$;
--   3. its CE region (12) is the set of $(C,E)$ with $C\le c$, $E\ge e$ for a point of the convex hull of the points (72), $\big(\sum_kp_k(z)(H(B)_{\rho_k}-H(E|X)_{\rho_k})-\sum_i\mu_i\log\mu_i,\ -\sum_i\mu_i\log\mu_i\big)$.
--
--   Here $\rho_k$ is the output of the $1\to k$ universal qudit cloner for the ensemble (45) with parameter $\mu$, and $p_k(z)=(1-z)^{d+1}z^{k-1}\binom{k+d-1}{d}$.
--
--   Differences from the source:
--   - reading: "the convex hull over the regions characterized by the following set of inequalities" (68)-(70) → convexHull of the union over μ ∈ Δ_d of the regions (68)-(70); reason: the regions are indexed by the parameter μ of the ensemble (45)
--   - reading: the ensemble parameters μ_1, …, μ_{d−1} with 1 − Σ μ_i in (45), and μ_1, …, μ_d in (51), (68), (72) → one probability vector p ∈ Δ_d (stdSimplex ℝ (Fin d)), cyclic shifts by Fin d subtraction; reason: both parametrizations describe the same probability vector; the paper uses them interchangeably
--   - reading: "the CQ (CE) trade-off curve for the qudit Unruh channel, given by the convex hull over the points (71) ((72))" → C_CQ = {(C,Q) ≥ 0 dominated by a point of conv(points (71))}; C_CE = {(C,E) : C ≤ c, E ≥ e for (c,e) ∈ conv(points (72))}; reason: the region bounded by the curve, as in Theorem 13; E in (68)-(70) is signed generation (17), in CE consumption (14)
--   - encoding: the qudit Unruh channel of Definition 1 (two-mode squeezers (2) with acceleration r), acting on single-excitation inputs → the channel of the explicit isometry (3) (unruhV d z) from ℂ^d into the tensor product of Bob's and Eve's d-mode Fock spaces, basis Fin d → ℕ, with z = tanh² r ∈ [0,1); reason: Eq. (3) is the paper's own formula for the squeezers on single-excitation inputs (quoted from [3]); 1/cosh^{d+1} r = (1−z)^{(d+1)/2} and tanh^{k−1} r = z^{(k−1)/2}; r ≥ 0 ↔ z ∈ [0,1); same channel
--   - encoding: ρ_k: output of the 1 → k cloner for an input of the form (45) (any purifications ψ_i) → entropies of clonerV d k on ens45 d p, with the canonical purifications |ψ_j⟩ = Σ_i √p(i−j) |i⟩|i⟩; reason: the entropies H(B), H(B|X), H(E|X) depend only on the marginals Tr_A ψ_j
--   - encoding: the series Σ_{k=1}^∞ p_k(z)(…) written by their values → tsum over k ≥ 1, with summability of each series asserted as an extra conjunct of the conclusion; reason: the series converge (|terms| ≤ p_k(z)·O(log k)); asserting it rules out the default value 0 of a non-summable tsum
--   - encoding: states (11) with pure φ_x^{AA'} → PureEnsemble: finite alphabet Fin m, distribution p, unit vectors φ_x in ℂ^r ⊗ ℂ^{A'} for a reference of any finite dimension r; reason: this is the class of states (11); every finite alphabet is some Fin m
--   - encoding: I(X;B), I(A⟩BX), I(AX;B) (and I(YX;B), I(Y;B|X), I(Y;E|X)) of the classical-quantum state (11) / (24) → the same quantities expanded in conditional entropies, H(B|X) = Σ_x p_X(x) H(B)_{ρ_x}, I(A⟩BX) = H(B|X) − H(AB|X), I(AX;B) = H(A|X) + H(B) − H(AB|X); reason: standard identities for a classical register X (and Y); same values
--   - encoding: entropies of infinite-dimensional output states → matrices over a countable basis, von Neumann entropy in [0,∞] defined through spectral decompositions in an orthonormal basis of ℓ², and a state enters a region only when the entropies it uses are finite (FiniteEntropies); reason: Lean has no trace-class functional calculus; for every input of these channels the entropies are finite, so the finiteness clause excludes no state
--   - encoding: logarithm of unspecified base (base d in the figures) → natural logarithm (Real.log, Real.negMulLog with 0 log 0 = 0); reason: every region and point is linear in the entropies, so a change of base rescales both sides of each identity by the same factor
--   - encoding: closure of the union (bar over ⋃ in (10), (12), (15), (19)) → closure of the union over n ≥ 1 of (1/n)·C^(1)(N^{⊗n}), tensor powers via the product isometry tensorPow; reason: same definition; the overline is in the PDF but lost in the text layer
-- source:
--   Jochym-O'Connor, Brádler, Wilde, Trade-off coding for universal qudit cloners motivated by the Unruh effect, arXiv:1103.0286v2, Theorem 14, p. 14

import Mathlib
import Definitions.hex_e0.hex_00.Def_QuditUnruh_Channel
import Definitions.hex_cc.hex_fa.Def_QuditUnruh_UnruhCloner
import Definitions.hex_12.hex_9e.Def_QuditUnruh_Regions
import Definitions.hex_5a.hex_87.Def_QuditUnruh_Tradeoff

/-!
Jochym-O'Connor, Brádler, Wilde, arXiv:1103.0286v2, Theorem 14, pp. 14-15:
"The quantum dynamic capacity region for the qudit Unruh channel, where C is the classical
communication rate, Q is the quantum communication rate, and E is the entanglement generation
rate, is given by the convex hull over the regions characterized by the following set of
inequalities:
`C + 2Q ≤ −∑_{i=1}^d μ_i log μ_i + ∑_{k=1}^∞ p_k(z)(H(B)_{ρ_k} − H(E|X)_{ρ_k})` (68),
`Q + E ≤ ∑_{k=1}^∞ p_k(z)(H(B|X)_{ρ_k} − H(E|X)_{ρ_k})` (69),
`C + Q + E ≤ ∑_{k=1}^∞ p_k(z)(H(B)_{ρ_k} − H(E|X)_{ρ_k})` (70),
where `ρ_k` is the output of the 1 → k universal qudit cloner with an input of the form of (45).
A special case of the CQE capacity region is the CQ trade-off curve for the qudit Unruh channel,
given by the convex hull over the following set of points:
`(∑_k p_k(z)(H(B)_{ρ_k} − H(B|X)_{ρ_k}), ∑_k p_k(z)(H(B|X)_{ρ_k} − H(E|X)_{ρ_k}))` (71),
and the CE trade-off curve for the qudit Unruh channel, given by the convex hull over the
following points: `(∑_k p_k(z)(H(B)_{ρ_k} − H(E|X)_{ρ_k}) − ∑_i μ_i log μ_i,
−∑_i μ_i log μ_i)` (72)."
`p_k(z) = (1 − z)^{d+1} z^{k−1} C(k+d−1, d)` (p. 16), `z = tanh² r ∈ [0, 1)`.

Formalization: the parameter `μ` of (45) and (68)-(72) is one probability vector `p ∈ Δ_d`;
"convex hull over the regions" is the convex hull of their union over `p`; the CQ and CE regions
are those bounded by the hulls of (71) and (72) (as in Theorem 13). The series converge, and the
statement asserts it, so no `tsum` carries a default value.
-/

namespace QuditUnruh

/-- **Theorem 14.** For `d ≥ 2` and `z ∈ [0, 1)`: the series in (68)-(72) converge for every
`p ∈ Δ_d`; the quantum dynamic (CQE) capacity region (15) of the qudit Unruh channel is the
convex hull of the union over `p ∈ Δ_d` of the regions (68)-(70); its CQ region (10) is bounded
by the convex hull of the points (71) and its CE region (12) by that of the points (72). -/
theorem theorem_14 (d : ℕ) (hd : 2 ≤ d) (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    (∀ p ∈ stdSimplex ℝ (Fin d),
      Summable (fun k : ℕ => termBE d z p (k + 1)) ∧
      Summable (fun k : ℕ => termBXE d z p (k + 1)) ∧
      Summable (fun k : ℕ => termBBX d z p (k + 1))) ∧
    capCQE (unruhV d z) = convexHull ℝ (⋃ p ∈ stdSimplex ℝ (Fin d), unruhRegionCQE d z p) ∧
    capCQ (unruhV d z) = cqRegionOf (point71 d z '' stdSimplex ℝ (Fin d)) ∧
    capCE (unruhV d z) = ceRegionOf (point72 d z '' stdSimplex ℝ (Fin d)) := by sorry

end QuditUnruh
