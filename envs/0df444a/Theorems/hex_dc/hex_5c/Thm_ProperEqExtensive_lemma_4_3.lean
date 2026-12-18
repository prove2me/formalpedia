-- Prove2me | Theorems.hex_dc.hex_5c.Thm_ProperEqExtensive_lemma_4_3
-- name    : ProperEqExtensive.lemma_4_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:02:54.471872+00:00
-- url     : https://prove2.me/theorems/dc5ce60e-2d02-5ab1-9a67-c08ef1c0ed31
-- title:
--   Lemma 4.3 — properties of the constrained λ-maximizers s^σ (corrected: clause 3 for ε̂ < 1/N²)
-- statement:
--   In the context of the proof of Theorem 4.2 ($\varepsilon>0$, $x^*$ an $\hat\varepsilon$-sequentially proper best response, $\lambda$ its behavioral distribution (5), $s^\sigma$ the strict $\lambda$-maximizer over $S_\sigma$), for every sequence $\sigma$: (1) $x^*[\sigma]\ge\lambda(s^\sigma)\ge x^*[\sigma]/N$; (2) if $s\in S_\sigma$ and $\langle s,u\rangle<u^*(\sigma)$ then $\lambda(s)\le\hat\varepsilon x^*[\sigma]$; (3) if $\hat\varepsilon<1/N^2$, $\langle s^\sigma,u\rangle=u^*(\sigma)$; (4) if $\sigma=ja$ is not the root, $s^\sigma$ agrees with $s^{p_j}$ off the subtree of $j$, and $s^{p_j}[\sigma]=1$ implies $s^\sigma=s^{p_j}$.
--
--   Differences from the source:
--   - reading: x*, λ, s^σ of the surrounding proof; "assume there are no ties" → hypothesis IsSec4Ctx: x* an ε̂-sequentially proper best response, λ by (5), s^σ the strict λ-maximizer over S_σ; reason: the lemma is stated inside the proof of Theorem 4.2 and is meaningless for unrelated objects
--   - correction: clause (3) for every ε > 0 → clause (3) under ε̂ < 1/N²; reason: the proof derives clause (3) "by taking ε̂ < 1/N²" (true for every ε ≤ 1); for ε = 100 (one decision with actions a, b, u = (0,1,0), x* = (1, 10⁻⁴, 1 − 10⁻⁴)) s^∅ = s_b has utility 0 < u*(∅) = 1
-- source:
--   Zhang, Anagnostides, Fragkia, Balcan and Sandholm, The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games, arXiv:2602.10096v1, Lemma 4.3, p. 11 (PDF 13)

import Mathlib
import Definitions.hex_49.hex_30.Def_ProperEqExtensive_Mass

namespace ProperEqExtensive

/-- arXiv:2602.10096v1, Lemma 4.3, p. 11 (PDF 13), in the context of the proof of Theorem 4.2
(`x*` an `ε̂`-sequentially proper best response, `λ` its behavioral distribution (5), `s^σ` the
`λ`-maximizer among the pure strategies playing to `σ`): for every sequence `σ`,
(1) `x*[σ] ≥ λ(s^σ) ≥ x*[σ]/N`; (2) if `s ∈ S_σ` and `⟨s,u⟩ < u*(σ)` then `λ(s) ≤ ε̂ · x*[σ]`;
(3) `⟨s^σ, u⟩ = u*(σ)` when `ε̂ < 1/N²` (the proof's condition; corrected, false for `ε = 100`); (4) if `σ = ja` is not the root, `s^σ` agrees with `s^{p_j}` off the
subtree of `j`, and `s^{p_j}[σ] = 1` implies `s^σ = s^{p_j}`. -/
theorem lemma_4_3 (T : TFDP) (u : Fin T.m → ℝ) (ε : ℝ) (xs : Fin T.m → ℝ)
    (sel : Fin T.m → (Fin T.m → ℝ)) (hctx : T.IsSec4Ctx u ε xs sel) (σ : Fin T.m) :
    (T.behav xs (sel σ) ≤ xs σ ∧ xs σ / T.nPure ≤ T.behav xs (sel σ)) ∧
    (∀ s ∈ T.pureThrough σ, ip u s < T.ustar u σ → T.behav xs s ≤ T.epsHat ε * xs σ) ∧
    (T.epsHat ε < 1 / (T.nPure : ℝ) ^ 2 → ip u (sel σ) = T.ustar u σ) ∧
    ∀ j, T.dec σ = some j →
      (∀ τ, ¬ T.InSub j τ → sel σ τ = sel (T.parent j) τ) ∧
      (sel (T.parent j) σ = 1 → sel σ = sel (T.parent j)) := by sorry

end ProperEqExtensive
