-- Prove2me | Theorems.hex_fa.hex_b9.Thm_AutobidInapprox_thm49_scale_params
-- name    : AutobidInapprox.thm49_scale_params
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:38:18.567106+00:00
-- url     : https://prove2.me/theorems/fab97f45-9d55-5a22-bff5-7a65d9eda84e
-- title:
--   Scale parameters in the proof of Theorem 4.9: $\eta d(|\Sigma|M+K)=\varepsilon|\mathcal C|$, $1-2d/\lambda=1-\varepsilon$
-- statement:
--   This lemma collects the scale parameters fixed in the proof of Theorem 4.9 (responsive learning sequences, welfare).
--
--   Let $\varepsilon>0$. Let $d\ge1$ be the degree of the label cover instance, $|\Sigma|\ge1$ its alphabet size, and $|\mathcal C|\ge1$ the number of clauses. The proof sets
--   $$M=\frac1\varepsilon,\qquad \lambda=\frac{2d}{\varepsilon},\qquad K=\frac{\lambda M(|\Sigma|-1)}{\varepsilon},\qquad \eta=\frac{\varepsilon|\mathcal C|}{d(|\Sigma|M+K)},\qquad \beta=\min\{\varepsilon^2,\eta M\}.$$
--   With these choices:
--
--   1. the contribution of the label autobidders to the final welfare display is
--   $$\eta\, d(|\Sigma|M+K)=\varepsilon|\mathcal C|;$$
--   2. the fraction of sound rounds guaranteed by Corollary 4.4 is
--   $$1-\frac{2d}{\lambda}=1-\varepsilon;$$
--   3. the value of a clause item to its incumbent is small:
--   $$\frac{1+\varepsilon}{M}=\varepsilon(1+\varepsilon);$$
--   4. the slack satisfies $0<\beta\le\varepsilon^2$ and $\beta\le\eta M$.
--
--   Together these turn every error term in the final welfare bound of Theorem 4.9 into $|\mathcal C|\,\Theta(\varepsilon)$.
--
--   **Formalization Note** $|\Sigma|$ and $|\mathcal C|$ are written `nS` and `nC`. All parameters are substituted explicitly into the statement.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 4.9, pp. 35-36 (parameter list and the final welfare display), Corollary 4.4

import Mathlib

namespace AutobidInapprox

/-- **Scale parameters of the proof of Theorem 4.9** (arXiv:2602.09110v1, p. 35). Let `d ≥ 1` be the
degree, `|Σ| = nS ≥ 1` the alphabet size and `|C| ≥ 1` the number of clauses. With `M = 1/ε`, `λ = 2d/ε`,
`K = λM(|Σ|−1)/ε`, `η = ε|C|/(d(|Σ|M+K))` and `β = min{ε², ηM}`:
the label-autobidder term of the final welfare display equals `ε|C|`, the sound-round fraction of
Corollary 4.4 is `1 − 2d/λ = 1 − ε`, the clause-item term `(1+ε)/M` equals `ε(1+ε)`, and
`0 < β ≤ ε²`, `β ≤ ηM`. -/
theorem thm49_scale_params (ε : ℝ) (d nS nC : ℕ) (hε : 0 < ε) (hd : 1 ≤ d) (hS : 1 ≤ nS)
    (hC : 1 ≤ nC) :
    (ε * nC / (d * (nS * (1 / ε) + (2 * d / ε) * (1 / ε) * (nS - 1) / ε))) *
        (d * (nS * (1 / ε) + (2 * d / ε) * (1 / ε) * (nS - 1) / ε)) = ε * nC ∧
      1 - 2 * d / (2 * d / ε) = 1 - ε ∧
      (1 + ε) / (1 / ε) = ε * (1 + ε) ∧
      0 < min (ε ^ 2) ((ε * nC / (d * (nS * (1 / ε) + (2 * d / ε) * (1 / ε) * (nS - 1) / ε))) * (1 / ε)) ∧
      min (ε ^ 2) ((ε * nC / (d * (nS * (1 / ε) + (2 * d / ε) * (1 / ε) * (nS - 1) / ε))) * (1 / ε)) ≤ ε ^ 2 ∧
      min (ε ^ 2) ((ε * nC / (d * (nS * (1 / ε) + (2 * d / ε) * (1 / ε) * (nS - 1) / ε))) * (1 / ε)) ≤
        (ε * nC / (d * (nS * (1 / ε) + (2 * d / ε) * (1 / ε) * (nS - 1) / ε))) * (1 / ε) := by
  sorry

end AutobidInapprox
