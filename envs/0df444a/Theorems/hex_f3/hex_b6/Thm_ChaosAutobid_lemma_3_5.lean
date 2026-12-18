-- Prove2me | Theorems.hex_f3.hex_b6.Thm_ChaosAutobid_lemma_3_5
-- name    : ChaosAutobid.lemma_3_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:47:41.367646+00:00
-- url     : https://prove2.me/theorems/f3b6b442-2488-53de-ba30-61084042b831
-- title:
--   Lemma 3.5 — the continuous negation is O(ln λ / λ)-accurate uniformly in time for Lipschitz inputs, and eventually from any start
-- statement:
--   **Lemma 3.5.** Let $L > 0$. There are constants $C > 0$ and $\lambda_0 \ge 1$, depending only on $L$, such that for every $\lambda \ge \lambda_0$, every $L$-Lipschitz input $m : [0, \infty) \to [1.1, 1.9]$ and the output of Lemma 3.4 initialized at $\bar m(0) = 3 - m(0)$,
--   $$\bar m_\lambda(t) = e^{-\lambda t}\int_0^t \lambda e^{\lambda\tau}(3 - m(\tau))\,d\tau + e^{-\lambda t}(3 - m(0)),$$
--   one has $|\bar m_\lambda(t) - (3 - m(t))| \le C\,\ln\lambda/\lambda$ for every $t \ge 0$. Without the initialization assumption, for every $\bar m(0)$ and every $\delta > 0$ there is $T$ with $|\bar m_\lambda(t) - (3 - m(t))| \le C\ln\lambda/\lambda + \delta$ for all $t \ge T$.
--
--   Differences from the source:
--   - reading: m the input of Lemma 3.4 (no regularity stated) → m is L-Lipschitz on [0, ∞) for a given L > 0; reason: the proof's first line introduces L with |m(t + τ) − m(t)| ≤ Lτ; an input multiplier following (3) with bounded utility is Lipschitz. Excluded cases: non-Lipschitz input paths
--   - reading: |m̄(t) − (3 − m(t))| ≤ Θ_λ(ln λ / λ) for all t ≥ 0 → ∃ C > 0, λ₀ ≥ 1 depending only on L, ∀ λ ≥ λ₀, ∀ t ≥ 0: |m̄_λ(t) − (3 − m(t))| ≤ C ln λ / λ; reason: the Θ is used as an upper bound uniform in t (the proof gives (L/λ)(1 + ln(2λ/L)))
--   - reading: 'in the context of Lemma 3.4, if in addition m̄(0) = 3 − m(0)' → m̄_λ is Lemma 3.4's formula with m̄(0) = 3 − m(0); reason: Lemma 3.4 identifies the output multiplier with this formula; 3 − m(0) ∈ [1.1, 1.9] lies in Lemma 3.4's range m̄(0) ≥ a for any a ∈ (1, 1.1]
--   - reading: 'Without the assumption regarding initialization, the continuous negation is still valid, but only for sufficiently large t.' → for every initial value m̄(0) and every δ > 0 there is T with |m̄_λ(t) − (3 − m(t))| ≤ C ln λ / λ + δ for all t ≥ T (same C, λ₀); reason: the sentence gives no threshold; "still valid" is read as the same bound, up to any δ > 0, from some time on
--   - generalization: m̄(0) in the range of Lemma 3.4 (the context) → every real m̄(0) in the large-t clause; reason: the formula is defined for every m̄(0) and its dependence on m̄(0) is e^{−λt}m̄(0), which vanishes as t grows; the statement specializes to the initial values Lemma 3.4 allows
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Chaos in Autobidding Auctions, arXiv:2602.09118v1, Lemma 3.5, p. 12 (PDF 14); proof pp. 37–38 (PDF 39–40)

import Mathlib

namespace ChaosAutobid

/-- **Lemma 3.5** (arXiv:2602.09118v1, p. 12, PDF 14; proof pp. 37–38, PDF 39–40): in the context
of Lemma 3.4, let the input multiplier `m : [0, ∞) → [1.1, 1.9]` be `L`-Lipschitz, and let the
output multiplier be given by Lemma 3.4's formula with the initialization `m̄(0) = 3 − m(0)`:
`m̄_λ(t) = e^{−λt} ∫_0^t λ e^{λτ} (3 − m(τ)) dτ + e^{−λt} (3 − m(0))`.
Then `|m̄_λ(t) − (3 − m(t))| = O(ln λ / λ)` uniformly in `t ≥ 0`: there are `C > 0` and `λ₀ ≥ 1`,
depending only on `L`, such that `|m̄_λ(t) − (3 − m(t))| ≤ C ln λ / λ` for every `λ ≥ λ₀` and every
`t ≥ 0`.

Without the initialization assumption the negation is still valid for sufficiently large `t`: for
every initial value `m̄(0)` and every `δ > 0`, eventually `|m̄_λ(t) − (3 − m(t))| ≤ C ln λ / λ + δ`.

**Formalization Note** The Lipschitz constant `L > 0` is the one introduced in the proof's first
line (`|m(t + τ) − m(t)| ≤ L τ`). The page's `≤ Θ_λ(ln λ / λ)` is an upper bound, written with
explicit constants; "valid for sufficiently large `t`" is read as the same bound up to any `δ > 0`
from some time on, for every real `m̄(0)`. -/
theorem lemma_3_5 (L : ℝ) (hL : 0 < L) :
    ∃ C lam₀ : ℝ, 0 < C ∧ 1 ≤ lam₀ ∧ ∀ lam : ℝ, lam₀ ≤ lam →
      ∀ m : ℝ → ℝ, (∀ t, 0 ≤ t → m t ∈ Set.Icc (1.1 : ℝ) 1.9) →
        (∀ s t, 0 ≤ s → 0 ≤ t → |m s - m t| ≤ L * |s - t|) →
        (∀ t, 0 ≤ t →
          |(Real.exp (-lam * t) * (∫ τ in (0 : ℝ)..t, lam * Real.exp (lam * τ) * (3 - m τ)) +
              Real.exp (-lam * t) * (3 - m 0)) - (3 - m t)| ≤ C * Real.log lam / lam) ∧
        ∀ mbar₀ : ℝ, ∀ δ : ℝ, 0 < δ → ∃ T : ℝ, ∀ t, T ≤ t → 0 ≤ t →
          |(Real.exp (-lam * t) * (∫ τ in (0 : ℝ)..t, lam * Real.exp (lam * τ) * (3 - m τ)) +
              Real.exp (-lam * t) * mbar₀) - (3 - m t)| ≤ C * Real.log lam / lam + δ := by sorry

end ChaosAutobid
