-- Prove2me | Theorems.hex_dc.hex_c2.Thm_CityLMW_depir_correct
-- name    : CityLMW.depir_correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:30:37.448041+00:00
-- url     : https://prove2.me/theorems/dcc25985-51e7-571a-8ed8-c242c37f5281
-- title:
--   Correctness of DEPIR from ASHE (Algorithm 4.3)
-- statement:
--   Let $d$ be prime and $N\le d^m$. If the ASHE scheme $E$ is correct for polynomials with at most $T\ge d^m$ terms and total degree $<D$, where $m(d-1)<D$, and $PP$ correctly evaluates polynomials of individual degree $<d$ over $E.R$, then $\mathrm{depirOfASHE}(d,m,N,E,PP)$ is perfectly correct.
-- source:
--   W.-K. Lin, E. Mook, D. Wichs, Doubly Efficient Private Information Retrieval and Fully Homomorphic RAM Computation from Ring LWE, STOC 2023, https://eprint.iacr.org/2022/1703, Algorithm 4.3 and the Correctness paragraph, pp. 21–22

import Definitions.hex_60.hex_c0.Def_CityLMW

namespace CityLMW

/-- **Correctness of Algorithm 4.3.** Let `d` be prime and `N ≤ d^m`. If the ASHE scheme `E`
is correct for polynomials with at most `T ≥ d^m` terms and total degree `< D` with
`m(d-1) < D`, and `PP` correctly evaluates polynomials of individual degree `< d` over `E.R`,
then `depirOfASHE d m N E PP` is perfectly correct. -/
theorem depir_correct (d m N : ℕ) [Fact d.Prime] (E : ASHE d) (PP : PolyPrep E.R m)
    (D T : ℕ) (hN : N ≤ d ^ m) (hD : m * (d - 1) < D) (hT : d ^ m ≤ T)
    (hE : E.Correct D T) (hPP : PP.Correct d) :
    (depirOfASHE d m N E PP).Correct := by sorry

end CityLMW
