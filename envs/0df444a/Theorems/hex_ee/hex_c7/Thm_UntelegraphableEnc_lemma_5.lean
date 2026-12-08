-- Prove2me | Theorems.hex_ee.hex_c7.Thm_UntelegraphableEnc_lemma_5
-- name    : UntelegraphableEnc.lemma_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:00:32.905966+00:00
-- url     : https://prove2.me/theorems/eec73a97-ebb5-56f7-8d25-3309643dff71
-- title:
--   Lemma 5 — relative-error bound for the k-th Haar moment of a flat state, with its trace-norm and projector consequences
-- statement:
--   **Lemma 5.** Let $P\in B(\mathbb C^{d^k})$ with $0\le P\le I$, and let $\sigma\in B(\mathbb C^d)$ be a state with $\|\sigma\|\le\varepsilon$. Suppose $k^2\le1/\varepsilon$. Then
--   $$\Big|\int\operatorname{Tr}\big[P\cdot(U\sigma U^*)^{\otimes k}\big]\,dU-\frac{\operatorname{Tr}[P]}{d^k}\Big|\le\frac{\operatorname{Tr}[P]}{d^k}\,7k^2\varepsilon .$$
--   It follows that $\big\|\int_{U(d)}(U\sigma U^*)^{\otimes k}dU-I/d^k\big\|_{\mathrm{Tr}}\le7k^2\varepsilon$, and that if $\sigma:=\frac1r\Pi$ for $\Pi$ a rank-$r$ projector and $k^2\le r$, then
--   $$\Big|\int\operatorname{Tr}\big[P\cdot(U\sigma U^*)^{\otimes k}\big]\,dU-\frac{\operatorname{Tr}[P]}{d^k}\Big|\le\frac{\operatorname{Tr}[P]}{d^k}\,\frac{7k^2}{r}.$$
--   $dU$ is the normalised Haar measure on $U(d)$, $\|\cdot\|$ the operator norm and $\|\cdot\|_{\mathrm{Tr}}=\frac12\|\cdot\|_1$. All three statements are required; no hypothesis on $d$ is added.
--
--   Differences from the source:
--   - encoding: $\int_{U(d)}(U\sigma U^*)^{\otimes k}dU$ (operator-valued integral) → the entrywise integral; reason: same operator
--   - encoding: "$\Pi$ a rank $r$ projector" → $\Pi^*=\Pi$, $\Pi^2=\Pi$, $\operatorname{rank}\Pi=r$; reason: the definition of an orthogonal projector of rank $r$
-- source:
--   Broadbent, Culf, Rochette, Optimal Untelegraphable Encryption and Implications for Uncloneable Encryption, arXiv:2510.00903v1, Lemma 5, p. 15

import Mathlib
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_11.hex_16.Def_UntelegraphableEnc_Basic

open Matrix MeasureTheory
open scoped ComplexOrder

namespace UntelegraphableEnc

/-- **Lemma 5** (arXiv:2510.00903v1, Lemma 5, p. 15). Let `P ∈ B(ℂ^{d^k})` with `0 ≤ P ≤ I`, and let
`σ ∈ B(ℂ^d)` be a state with `‖σ‖ ≤ ε`. Suppose `k² ≤ 1/ε`; then
`|∫ Tr[P · (UσU*)^{⊗k}] dU − Tr[P]/d^k| ≤ (Tr[P]/d^k) 7k²ε`.
It follows that `‖∫_{U(d)} (UσU*)^{⊗k} dU − I/d^k‖_Tr ≤ 7k²ε`, and that if `σ := (1/r)Π` for `Π` a
rank-`r` projector (`Proj`) and `k² ≤ r`, then
`|∫ Tr[P · (UσU*)^{⊗k}] dU − Tr[P]/d^k| ≤ (Tr[P]/d^k)(7k²/r)`.

`dU` is the normalised Haar measure on `U(d)`, `‖·‖` the operator norm, `‖·‖_Tr = ½‖·‖₁`. -/
theorem lemma_5 :
    (∀ (d k : ℕ) (σ : Matrix (Fin d) (Fin d) ℂ) (ε : ℝ), IsDensity σ → opNorm σ ≤ ε →
      (k : ℝ) ^ 2 ≤ 1 / ε →
      (∀ P : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ, P.PosSemidef → (1 - P).PosSemidef →
        |∫ U, ((P * tensorPow k ((U : Matrix (Fin d) (Fin d) ℂ) * σ *
              star (U : Matrix (Fin d) (Fin d) ℂ))).trace).re
            ∂(QAdvFew.PoQOracle.Supplement.haarU (Fin d)) - (P.trace).re / (d : ℝ) ^ k| ≤
          (P.trace).re / (d : ℝ) ^ k * (7 * (k : ℝ) ^ 2 * ε)) ∧
      traceNorm (matIntegral (QAdvFew.PoQOracle.Supplement.haarU (Fin d))
          (fun U => tensorPow k ((U : Matrix (Fin d) (Fin d) ℂ) * σ *
            star (U : Matrix (Fin d) (Fin d) ℂ))) - ((d : ℂ) ^ k)⁻¹ • (1 : Matrix _ _ ℂ)) ≤
        7 * (k : ℝ) ^ 2 * ε) ∧
    (∀ (d k r : ℕ) (Proj : Matrix (Fin d) (Fin d) ℂ), Projᴴ = Proj → Proj * Proj = Proj → Proj.rank = r →
      (k : ℝ) ^ 2 ≤ r →
      ∀ P : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ, P.PosSemidef → (1 - P).PosSemidef →
        |∫ U, ((P * tensorPow k ((U : Matrix (Fin d) (Fin d) ℂ) * (((r : ℂ))⁻¹ • Proj) *
              star (U : Matrix (Fin d) (Fin d) ℂ))).trace).re
            ∂(QAdvFew.PoQOracle.Supplement.haarU (Fin d)) - (P.trace).re / (d : ℝ) ^ k| ≤
          (P.trace).re / (d : ℝ) ^ k * (7 * (k : ℝ) ^ 2 / r)) := by sorry

end UntelegraphableEnc
