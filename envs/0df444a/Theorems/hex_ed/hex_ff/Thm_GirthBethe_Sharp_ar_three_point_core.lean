-- Prove2me | Theorems.hex_ed.hex_ff.Thm_GirthBethe_Sharp_ar_three_point_core
-- name    : GirthBethe.Sharp.ar_three_point_core
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:13:27.804204+00:00
-- url     : https://prove2.me/theorems/edffd955-4530-57b5-b7ef-8b7769f09295
-- title:
--   Anari–Rezaei Lemma 12 for $n=3$ on $q,s\le 11/25$
-- statement:
--   For $(q,r,s)\in\Delta_3$ the function of Definition 11 in the source is $$\varphi(q,r,s)=q\log q+s\log s-(1-q+s)\log(1-q)-(1+q-s)\log(1-s)-2(q+s)\log(q+s)$$ (after substituting $r=1-q-s$). For all $0\le q\le 11/25$ and $0\le s\le 11/25$,
--
--   $$q\log q+s\log s-(1-q+s)\log(1-q)-(1+q-s)\log(1-s)-2(q+s)\log(q+s)\le\log 2.$$
--
--   The square $[0,11/25]^2$ contains the region $U=\{q,s\le 1-\gamma\}$ that remains after the merge Lemma 13 has been applied, so this is the base case $n=3$ of the bound $\varphi\le\log 2$. The source verifies it with exact rational arithmetic on a grid.
--
--   **Formalization Note** Uses $0\log 0=0$ via Lean's $\log 0=0$.
-- source:
--   Anari–Rezaei, A tight analysis of Bethe approximation for permanent, arXiv:1811.02933v2, pp. 16–18, proof of Lemma 12 for n = 3 (region U and the exponentiated form of φ)

import Mathlib

namespace GirthBethe.Sharp

/-- Anari–Rezaei, proof of Lemma 12 for `n = 3` (arXiv:1811.02933v2, pp. 16–18): on the region `q, s ≤ 11/25` (which contains `U = {q, s ≤ 1 - γ}`), `φ(q, 1 - q - s, s) ≤ log 2`, written out explicitly. -/
theorem ar_three_point_core (q s : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 11 / 25) (hs : 0 ≤ s)
    (hs' : s ≤ 11 / 25) :
    q * Real.log q + s * Real.log s - (1 - q + s) * Real.log (1 - q) -
        (1 + q - s) * Real.log (1 - s) - 2 * ((q + s) * Real.log (q + s)) ≤ Real.log 2 := by sorry

end GirthBethe.Sharp
