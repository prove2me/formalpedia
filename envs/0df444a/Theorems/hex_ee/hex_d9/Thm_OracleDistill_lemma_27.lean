-- Prove2me | Theorems.hex_ee.hex_d9.Thm_OracleDistill_lemma_27
-- name    : OracleDistill.lemma_27
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:48:55.407512+00:00
-- url     : https://prove2.me/theorems/eed95f26-4ed6-57ed-afe8-cab308af7962
-- title:
--   Lemma 27 — two-sided bound on Mr and its three asymptotic regimes
-- statement:
--   (Asymptotics of `M_r`; arXiv:2609.31596v1, Lemma 27, p. 69). Let `M_r = ∑_{j=0}^r C(n,j)` with `1 ≤ r ≤ n/2`. Then `C(n,r) ≤ M_r ≤ ((n−r+1)/(n−2r+1)) C(n,r)` (D24), and consequently `M_r = Θ(n^r)` for `r` a constant; `M_r = (n/r)^{(1+o(1))r}` for `r = ω(1)` and `r = o(n)`; `M_r = Θ(2^{nH(α)}/√n)` for `r = ⌊αn⌋` with constant `α ∈ (0, 1/2)` (D25), where the implicit constants depend only on `r` in the first case and only on `α` in the third. Encoding: `Θ` as explicit two-sided constants for all large `n`; the middle regime as `ln M_r / (r ln(n/r)) → 1` along every sequence `r(n) → ∞` with `r(n)/n → 0`.
--
--   Differences from the source:
--   - encoding: Θ(·) and (n/r)^{(1+o(1))r} → explicit constants c₁, c₂ > 0 and n₀ (depending only on r, resp. α) for the first and third regimes; for the second, ln M_r / (r ln(n/r)) → 1 along every sequence r(n) → ∞ with r(n)/n → 0; reason: reading R1 of the brief (O/Ω/Θ as existential constants in the stated order)
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 27, p. 69

import Mathlib
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 27** (Asymptotics of `M_r`; arXiv:2609.31596v1, Lemma 27, p. 69). Let
`M_r = ∑_{j=0}^r C(n,j)` with `1 ≤ r ≤ n/2`. Then `C(n,r) ≤ M_r ≤ ((n−r+1)/(n−2r+1)) C(n,r)` (D24),
and consequently `M_r = Θ(n^r)` for `r` a constant; `M_r = (n/r)^{(1+o(1))r}` for `r = ω(1)` and
`r = o(n)`; `M_r = Θ(2^{nH(α)}/√n)` for `r = ⌊αn⌋` with constant `α ∈ (0, 1/2)` (D25), where the
implicit constants depend only on `r` in the first case and only on `α` in the third.
Encoding: `Θ` as explicit two-sided constants for all large `n`; the middle regime as
`ln M_r / (r ln(n/r)) → 1` along every sequence `r(n) → ∞` with `r(n)/n → 0`. -/
theorem lemma_27 :
    (∀ n r : ℕ, 1 ≤ r → 2 * r ≤ n →
      (n.choose r : ℝ) ≤ Mr n r ∧
        (Mr n r : ℝ) ≤ ((n : ℝ) - r + 1) / ((n : ℝ) - 2 * r + 1) * n.choose r) ∧
    (∀ r : ℕ, 1 ≤ r → ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      c₁ * (n : ℝ) ^ r ≤ Mr n r ∧ (Mr n r : ℝ) ≤ c₂ * (n : ℝ) ^ r) ∧
    (∀ r : ℕ → ℕ, Tendsto r atTop atTop →
      Tendsto (fun n : ℕ => (r n : ℝ) / n) atTop (𝓝 0) →
      Tendsto (fun n : ℕ => Real.log (Mr n (r n)) / ((r n : ℝ) * Real.log ((n : ℝ) / r n)))
        atTop (𝓝 1)) ∧
    (∀ α : ℝ, 0 < α → α < 1 / 2 → ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      c₁ * (2 : ℝ) ^ ((n : ℝ) * H2 α) / Real.sqrt n ≤ Mr n (Nat.floor (α * n)) ∧
      (Mr n (Nat.floor (α * n)) : ℝ) ≤ c₂ * (2 : ℝ) ^ ((n : ℝ) * H2 α) / Real.sqrt n) := by sorry

end OracleDistill
