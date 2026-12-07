-- Prove2me | Theorems.hex_ec.hex_e3.Thm_Antidistinguishability_n5_sqrt5_cancellation_poly
-- name    : Antidistinguishability.n5_sqrt5_cancellation_poly
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T17:40:56.600969+00:00
-- url     : https://prove2.me/theorems/ece38fb8-8531-5196-bc46-4ea1a06f0d5b
-- title:
--   $\sqrt{5}$-Cancellation Identity for the $n=5$ Equimodular Circulant Family
-- statement:
--   For every $t \in \mathbb{Z}$, the coefficient of $\sqrt{5}$ in the difference between the lag-1 and lag-2 squared off-diagonal moduli of the $n=5$ circulant Gram matrix satisfies:
--
--   $$t^2(t + 1)^2 + t^2 - (t + 1)^2 \;=\; t^4 + 2t^3 + t^2 - 2t - 1 \;=\; p_5(t).$$
--
--   Hence the $\sqrt{5}$ discrepancy vanishes precisely on the zero locus of $p_5(t)$, forcing exact equimodularity across all 10 off-diagonal overlaps.
--
--   **Formalization Note** Standalone integer identity (`ARR-2026-3MMY4DT0Q88FJRNP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Tightness at n=5 and Breakdown for n >= 10 of Pairwise Overlap Bounds for Quantum Antidistinguishability", AIRR.SCIENCE record ARR-2026-3MMY4DT0Q88FJRNP (v1), https://airr.science/papers/ARR-2026-3MMY4DT0Q88FJRNP/ — src/lean/AntidistinguishabilityCore.lean#L130-L142

theorem Antidistinguishability.n5_sqrt5_cancellation_poly (t : Int) :
    t * t * ((t + 1) * (t + 1)) + t * t - (t + 1) * (t + 1)
      = (t * t * t * t) + 2 * (t * t * t) + t * t - 2 * t - 1 := by sorry
