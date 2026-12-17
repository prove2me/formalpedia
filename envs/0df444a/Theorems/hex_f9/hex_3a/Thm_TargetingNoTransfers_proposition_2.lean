-- Prove2me | Theorems.hex_f9.hex_3a.Thm_TargetingNoTransfers_proposition_2
-- name    : TargetingNoTransfers.proposition_2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:59:32.368609+00:00
-- url     : https://prove2.me/theorems/f93a92e9-f349-5774-97b0-e5dec67ffca6
-- title:
--   Proposition 2 — symmetric case: stochastically decreasing ratios imply optimality of the pure option mechanism
-- statement:
--   Under the standing assumptions, assume $s_1=\dots=s_N$ and that $g$ and $\lambda$ are exchangeable. If for every $i$ the random vector $(\Theta_1/\Theta_i,\dots,\Theta_N/\Theta_i)$, $\Theta\sim G$, is $\ge$-stochastically decreasing in $\lambda(\Theta)\Theta_i$ conditional on $\{\Theta_i\ge\Theta_j\ \forall j\ne i\}$ (Definition 6, $\ge$ the coordinatewise order), then the pure option mechanism is optimal.
--
--   Differences from the source:
--   - generalization: primitives derived from a value distribution F (λ(Θ) = E[Σ_j V_j | Θ], G the law of Θ = V/Σ_j V_j) → abstract primitives P = (λ, g, s) with P.Standing: λ measurable, 0 ≤ λ ≤ C on Γ, λ > 0 G-a.e.; g a density of G on Γ satisfying Assumption 1; reason: the captain brief allows abstract primitives; every F-derived triple has these properties (λ bounded because V is, positive because F({0}) = 0), so the source statement is the special case
--   - reading: supplies s > 0 → every coordinate s_i > 0 (s ≫ 0); reason: Definition 1 needs q ∈ R^N_{++} with all supplies binding; Proposition 3 and Lemma 12 state s ≫ 0 and footnote 7 treats zero coordinates separately
--   - encoding: g ∈ H¹(Γ) (Assumption 1) with boundary and interface integrals taken with the Sobolev trace of g (p. 44) → the weak gradient (P.grad, weak-derivative identity against smooth test functions compactly supported in Γ°) and the trace (P.tr, Green's identity of Theorem 5 on Γ and on every pure-option region Γ_i(q)) are carried as data; reason: Mathlib has no Sobolev spaces or traces; for g ∈ H¹ these objects exist and are unique a.e. (the quasi-continuous representative is the trace on every such face), so no instance is excluded
--   - encoding: points and allocations in R^N, goods 1,…,N, m and σ the (N−1)- and (N−2)-dimensional Lebesgue/Hausdorff measures → EuclideanSpace ℝ (Fin N), goods Fin N, m and σ the normalized Hausdorff measures (ω_d/2^d)·μH[d]; reason: Hausdorff measure needs the Euclidean metric; the normalization makes μH[d] the d-dimensional surface measure
--   - encoding: allocation rules x : Γ → R^N_+ (measurability implicit in the integrals of (S'), (O')) → components of x are G-integrable (which carries a.e.-strong measurability); integrals of (S') are componentwise Bochner integrals; reason: a non-integrable rule cannot satisfy (S') in the paper's sense; this rules out the Bochner junk value 0
--   - encoding: the pure option mechanism is optimal → PureIsOptimal P: a pure option mechanism exists and every pure option mechanism solves Problem 1; reason: by Fact 1 the mechanism exists and all tie-breakings are feasible with equal welfare, so this is the paper's phrase
--   - reading: g and λ exchangeable → g and λ invariant under every coordinate permutation, m-a.e. on Γ; reason: g and λ are densities/conditional expectations defined up to null sets; for g this is exchangeability of G
--   - reading: ⪰-stochastic dominance (first order) in Definition 6 → L₂(B) ≤ L₁(B) for every measurable ⪰-upper set B; reason: the standard first-order definition; for the closed order ≥ on R^N it is equivalent to the increasing-function form (Strassen, Theorem 4)
-- source:
--   Tokarski, Targeting Without Transfers, arXiv:2602.00487v7, Proposition 2, p. 18

import Mathlib
import Definitions.hex_0e.hex_82.Def_TargetingNoTransfers_Conditions

open MeasureTheory

namespace TargetingNoTransfers

/-- **Proposition 2** (Tokarski, *Targeting Without Transfers*, arXiv:2602.00487v7, Proposition 2, p. 18). Assume `s_1 = … = s_N` and let `g` and `λ` be
exchangeable. Then the pure option mechanism is optimal if, for every `i`, the random vector
`(Θ_1/Θ_i, …, Θ_N/Θ_i)` is `≥`-stochastically decreasing in `λ(Θ)Θ_i` conditional on
`Θ_i ≥ Θ_j` for all `j ≠ i`.

**Formalization Note.** `Θ ∼ G`; `≥` is the coordinatewise order on `ℝ^N`; stochastic
decrease is Definition 6 with first-order dominance over measurable upper sets.
Exchangeability is invariance under coordinate permutations, `m`-a.e. on `Γ`.
-/
theorem proposition_2 {N : ℕ} (P : Primitives N) (hP : P.Standing) (hs : ∀ i j, P.s i = P.s j)
    (hg : IsExchangeable P.g) (hlam : IsExchangeable P.lam)
    (hcond : ∀ i : Fin N,
      IsStochDecreasing P.G (fun θ => mk (fun k => θ k / θ i)) (fun θ => P.lam θ * θ i)
        {θ | ∀ j, j ≠ i → θ j ≤ θ i} (fun a b => ∀ k, a k ≤ b k)) :
    PureIsOptimal P := by sorry

end TargetingNoTransfers
