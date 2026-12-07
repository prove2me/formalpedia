-- Prove2me | Theorems.hex_eb.hex_11.Thm_CityLMW_to_poly
-- name    : CityLMW.to_poly
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:30:38.762322+00:00
-- url     : https://prove2.me/theorems/eb11c04a-c64a-57af-ba8f-888e69690625
-- title:
--   Claim 4.2.1 — databases as low-degree polynomials
-- statement:
--   For a prime $d$, $N\le d^m$ and $\mathrm{DB}\in\{0,1\}^N$, the polynomial $f_{\mathrm{DB}}=\mathrm{toPoly}(d,m,\mathrm{DB})$ has individual degree $<d$, total degree $\le m(d-1)$, at most $d^m$ terms, and $f_{\mathrm{DB}}(\mathrm{digits}(i))=\mathrm{DB}[i]$ for every $i<N$.
-- source:
--   W.-K. Lin, E. Mook, D. Wichs, Doubly Efficient Private Information Retrieval and Fully Homomorphic RAM Computation from Ring LWE, STOC 2023, https://eprint.iacr.org/2022/1703, Claim 4.2.1, p. 20, and the degree/term bounds in Algorithm 4.3 step 1, p. 21

import Definitions.hex_60.hex_c0.Def_CityLMW

namespace CityLMW

open MvPolynomial

/-- **Claim 4.2.1 (databases as polynomials).** For a prime `d` and `N ≤ d^m`, the polynomial
`f_DB = toPoly d m DB` has individual degree `< d`, total degree `≤ m(d-1)`, at most `d^m`
terms, and `f_DB(digits(i)) = DB[i]` for every `i < N`. -/
theorem to_poly (d m : ℕ) [Fact d.Prime] {N : ℕ} (hN : N ≤ d ^ m) (DB : Fin N → Bool) :
    IndivDegLT d (toPoly d m DB) ∧ (toPoly d m DB).totalDegree ≤ m * (d - 1) ∧
      (toPoly d m DB).support.card ≤ d ^ m ∧
      ∀ i : Fin N, eval (digits d m i) (toPoly d m DB) = bit (DB i) := by sorry

end CityLMW
