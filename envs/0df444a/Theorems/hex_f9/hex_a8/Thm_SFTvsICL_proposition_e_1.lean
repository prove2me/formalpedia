-- Prove2me | Theorems.hex_f9.hex_a8.Thm_SFTvsICL_proposition_e_1
-- name    : SFTvsICL.proposition_e_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:32.297016+00:00
-- url     : https://prove2.me/theorems/f9a848ed-2153-5816-ba92-00859671a5b8
-- title:
--   Proposition E.1 — under Assumption 5.4 the optimal SFT demand exceeds the optimal ICL demand
-- statement:
--   Consider the errors (4.1) with $0<\alpha\le1$, a set $\mathcal T$ of feasible types, and rates $0<R_{\rm ICL}<R_{\rm SFT}$ satisfying Assumption 5.4. Then for every $t\in\mathcal T$ and $H>0$, $R_{\rm SFT}N_{\rm SFT}(t,H)>R_{\rm ICL}N_{\rm ICL}(t,H)$, for any minimizers $N_{\rm SFT}(t,H)$ of $E_{\rm SFT}(t,N)+R_{\rm SFT}HN$ and $N_{\rm ICL}(t,H)$ of $E_{\rm ICL}(t,N)+R_{\rm ICL}HN$ over $N\ge0$.
--
--   Differences from the source:
--   - reading: N_a(t, H) = argmin_{N ≥ 0}{E_a(t, N) + R_a H N} → any minimizers NS, NI (IsOptN41); reason: under (4.1) with α < 1 the minimizer need not be unique (Proposition G.2 gives only a sufficient condition for convexity); the inequality is stated for all minimizers
--   - encoding: Assumption 5.4: R_SFT ≥ R_ICL · sup_{t∈T}(rβ(t)/(d − r))^{1/α} → for every t ∈ S: σ̄ > 0, r < d and R_ICL(rβ(t)/(d − r))^{1/α} ≤ R_SFT (Assumption54); reason: the supremum is finite only when every term is (d > r, σ̄ > 0), and then the inequality with the supremum is the inequality for every t
--   - reading: user type t = (d, r, σ̄, σ̃, m, π, τ) in 'any compact, feasible subset of these parameters' (p. 15); 'feasible' is not defined → t ∈ ℝ⁷ with 0 < d, 0 ≤ r ≤ d, σ̄ ≥ 0, σ̃ > 0 and m, π, τ > 0 (IsFeasibleType); d and r are real parameters; reason: m, π, τ > 0 is Assumption 3.5 (p. 13); σ̃ > 0 is the noise level of (2.3) (at σ̃ = 0 the ICL error drops discontinuously and no best response exists); Section 4 lets r range over the interval [0, d] (pp. 19–20); every type space with integer d, r is a special case
--   - reading: R_a units of resource per sample with R_SFT > R_ICL (p. 9) → 0 < R_ICL < R_SFT; reason: a per-sample resource amount is positive; with R_ICL = 0 ICL samples are free and the ICL best response does not exist
--   - encoding: errors (4.1) with E_SFT(t, Ñ) → +∞ as Ñ ↓ 0 when d > r (pp. 16–17) → EReal-valued errors err41 with E_SFT(t, 0) = ⊤ when r < d (and rζ when r = d, where the term 2(d − r)σ̃²/Ñ^α vanishes); reason: the limit value at Ñ = 0; the errors agree with (4.1) for every Ñ > 0
--   - generalization: t in the compact type space T of Section 2.2 (with its distribution T) → t in any set S of feasible types (no compactness, no distribution); reason: the claim is pointwise in t and Assumption 5.4 is imposed on S; every compact type space is such a set
-- source:
--   Fengzhuo Zhang, Zhuoran Yang and Dirk Bergemann, Supervised Fine-Tuning vs. In-Context Learning: An Equilibrium Analysis of LLM Personalization under Congestion, arXiv:2607.14371v1, Proposition E.1, p. 56

import Mathlib
import Definitions.hex_bc.hex_84.Def_SFTvsICL_Model41

namespace SFTvsICL

open scoped NNReal

/-- **Proposition E.1** (arXiv:2607.14371v1, p. 56). Under Assumption 5.4 (errors (4.1),
`0 < α ≤ 1`), for every type `t ∈ T` and `H > 0`, `R_SFT N_SFT(t, H) > R_ICL N_ICL(t, H)`, where
`N_a(t, H)` is any minimizer of `E_a(t, N) + R_a H N` over `N ≥ 0`. -/
theorem proposition_e_1 (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (S : Set UserType)
    (hS : ∀ t ∈ S, IsFeasibleType t) (RI RS : ℝ) (hRI : 0 < RI) (hRS : RI < RS)
    (h54 : Assumption54 α S RI RS) :
    ∀ t ∈ S, ∀ H : ℝ, 0 < H → ∀ NS NI : ℝ≥0,
      IsOptN41 α t RI RS .SFT H NS → IsOptN41 α t RI RS .ICL H NI →
        RI * (NI : ℝ) < RS * (NS : ℝ) := by sorry

end SFTvsICL
