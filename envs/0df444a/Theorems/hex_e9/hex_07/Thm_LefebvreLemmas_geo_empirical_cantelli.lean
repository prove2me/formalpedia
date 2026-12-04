-- Prove2me | Theorems.hex_e9.hex_07.Thm_LefebvreLemmas_geo_empirical_cantelli
-- name    : LefebvreLemmas.geo_empirical_cantelli
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:36:01.9588+00:00
-- url     : https://prove2.me/theorems/e907c790-0414-5fcc-8b5b-8844b37de41c
-- title:
--   Empirical cantelli
-- statement:
--   Let $x_1,\dots,x_n\in\mathbb R$ ($n\ge1$), $\mu=\frac1n\sum_ix_i$, $V=\sum_i(x_i-\mu)^2$ and $t>0$. Then
--   $$\#\{i: x_i\ge\mu+t\}\,\big(V+nt^2\big)\le nV,$$
--   i.e. with $\sigma^2=V/n$ the empirical proportion of $x_i\ge\mu+t$ is at most $\sigma^2/(\sigma^2+t^2)$ (Cantelli's one-sided inequality for the uniform distribution on the sample).
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original formalization; folklore (finite-sample case of Cantelli's one-sided Chebyshev inequality).

import Mathlib

set_option autoImplicit false

universe u

namespace LefebvreLemmas

/-- Finite-sample (empirical) Cantelli inequality: for reals `x_i` (`i` in a nonempty finite type of size `n`) with mean `μ` and sum of squared deviations `V`, and `t > 0`, `#{i | μ + t ≤ x_i} · (V + n t²) ≤ n V`. -/
theorem geo_empirical_cantelli {ι : Type u} [Fintype ι] [Nonempty ι] (x : ι → ℝ) (μ V t : ℝ)
    (hμ : μ = (∑ i, x i) / Fintype.card ι) (hV : V = ∑ i, (x i - μ) ^ 2) (ht : 0 < t) :
    ((Finset.univ.filter (fun i => μ + t ≤ x i)).card : ℝ) * (V + Fintype.card ι * t ^ 2) ≤
      Fintype.card ι * V := by
  sorry

end LefebvreLemmas
