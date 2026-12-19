-- Prove2me | Theorems.hex_fe.hex_8c.Thm_MultidimBFM_lemma_4_13
-- name    : MultidimBFM.lemma_4_13
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:27:19.922602+00:00
-- url     : https://prove2.me/theorems/fe8c6d5c-df82-57aa-a522-9a16f91c1f83
-- title:
--   Lemma 4.13 — VCG payments make XOS-UniBF universally budget feasible (corrected: ∅ when λV₁ = 0)
-- statement:
--   Under no-overbidding, for a nonnegative XOS valuation $v$, monotone normalized cost classes, $B>0$, any parameters $\lambda\in[0,1/2]$, $p\in[0,1]$, any $e^*=\arg\max_ev(e)$ and any step-3 constrained-demand answer, there exist payments that combined with Algorithm XOS-UniBF yield a universally budget-feasible mechanism.
--
--   Differences from the source:
--   - encoding: finite item set U, players N = [k], partition {G_i} of U → items Fin n, players Fin k with 0 < k, partition given by owner : Fin n → Fin k (G_i = owner⁻¹(i), possibly empty); reason: Lean convention; every partition of U among k players is an owner map, and a player owning no item is inert
--   - encoding: private cost c_i : 2^{G_i} → ℝ₊, monotone and normalized, from a public class C_i → c_i : Finset (Fin n) → ℝ with c_i(S) = c_i(S ∩ G_i), c_i(∅) = 0, monotone (IsCostFn / IsCostClass); reason: bijection with the paper’s cost functions on 2^{G_i}; nonnegativity follows from normalization and monotonicity
--   - encoding: XOS valuation v : 2^U → ℝ₊ (maximum of finitely many additive functions, coefficients of any sign), normalized → CompDesignBFM.IsXOS v together with IsValuation v (v(∅) = 0, v ≥ 0); reason: same class: the published definition is the maximum of a nonempty finite family of real additive clauses and bundles nothing else
--   - encoding: budget B (the algorithm divides by B) → 0 < B; reason: nondegeneracy: κ = λV₁/B is undefined at B = 0, and a negative budget admits no outcome
--   - encoding: e* = argmax_{e ∈ U} v(e) (§4.3) → any estar : Fin n with IsTopItem v estar; reason: ties open; e* exists exactly when U ≠ ∅, and for U = ∅ every mechanism outputs ∅ and the claim is empty
--   - encoding: randomized mechanism (random player split, coin) together with suitable payments → FinMixMech over the finite outcome space with the algorithm’s probabilities and an existentially quantified payment rule for every outcome, a function of the reported profile; reason: the algorithm draws finitely many random bits; universal budget feasibility = every outcome of positive probability is a deterministic budget-feasible mechanism
--   - reading: argmax / argmin steps (ties unspecified) → every selection rule meeting the argmax / argmin specification, quantified universally; reason: a mechanism is a fixed function of the reports; the claim has to hold whichever optimizer the oracle returns
--   - correction: step 3 with price κ = λV₁/B for every λ ∈ [0, 1/2] and V₁ ≥ 0 → step 3 outputs ∅ (no payment) when λV₁ = 0 (V₁ = 0 or λ = 0); reason: at λV₁ = 0 (V₁ = 0, e.g. N₁ = ∅ with probability 2^{-k}, or the allowed λ = 0) κ = 0: the printed VCG payment (1/κ)(…) is undefined and step 3 ignores costs (two zero-value items of one N₂ player, each of cost B, may be selected together, and no payment is then both IR and within budget) (DISPROOF.md §1)
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Lemma 4.13, p. 21, PDF 22

import Mathlib
import Definitions.hex_2e.hex_d0.Def_CompDesignBFM_IsXOS
import Definitions.hex_c4.hex_b5.Def_MultidimBFM_Section4

namespace MultidimBFM

/-- **Lemma 4.13** (Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism
Design, arXiv:2508.09367v3, Lemma 4.13, p. 21, PDF 22). There exist payments that when combined
with Algorithm XOS-UniBF yield a universally budget-feasible mechanism.

**Formalization Note.** Setting of §4.3: XOS valuation `v ≥ 0` (`CompDesignBFM.IsXOS`), monotone
normalized cost classes satisfying no-overbidding, any parameters `λ ∈ [0, 1/2]`, `p ∈ [0, 1]`,
budget `B > 0`, any `e* = argmax_e v(e)` (so `n ≥ 1`) and any step-3 selection rule; step 3
outputs `∅` when `λV₁ = 0`, i.e. when `V₁ = 0` or `λ = 0` (boundary repair: `κ = λV₁/B = 0`
leaves the VCG payments undefined and lets step 3 select a costly zero-value set). -/
theorem lemma_4_13 {n k : ℕ} (hk : 0 < k) (owner : Fin n → Fin k)
    (C : Fin k → Set (CostFn n)) (hC : IsCostClass owner C)
    (v : Finset (Fin n) → ℝ) (hv : IsValuation v) (hxos : CompDesignBFM.IsXOS v)
    (B : ℝ) (hB : 0 < B) (hNO : NoOverbidding owner C B)
    (lam p : ℝ) (hlam : 0 ≤ lam ∧ lam ≤ 1 / 2) (hp : 0 ≤ p ∧ p ≤ 1)
    (estar : Fin n) (hestar : IsTopItem v estar)
    (sel : Split k → Profile n k → Finset (Fin n)) (hsel : IsUniBFSel owner C v B lam sel) :
    ∃ pay : Split k × Bool → Profile n k → Fin k → ℝ,
      (FinMixMech.ofRules (coinProb p) (uniBFAlloc owner v B lam sel estar) pay).IsUniversallyBF
        owner C B := by sorry

end MultidimBFM
