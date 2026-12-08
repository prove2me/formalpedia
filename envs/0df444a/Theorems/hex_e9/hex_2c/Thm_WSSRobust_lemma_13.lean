-- Prove2me | Theorems.hex_e9.hex_2c.Thm_WSSRobust_lemma_13
-- name    : WSSRobust.lemma_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:40:40.294504+00:00
-- url     : https://prove2.me/theorems/e92c3525-3c64-57c4-90ab-dc66887a5e44
-- title:
--   Lemma 13 (spread bound for single-slot operators): $\operatorname{spread}(h^f_i(R))\le\Delta(f)$
-- statement:
--   For any register $i\in[n]$ and any state $R$ on the remaining $n-1$ registers:
--
--   - $\operatorname{spread}(h^f_i(R))\le\Delta(f)$ for every real function $f$ on partitions of $n$ with at most $d$ parts (eq. (21));
--   - $\operatorname{spread}(h^f_i(R))\le1/n$ for $f(\lambda)=\lambda_k/n$ (every $k$) and for $f(\lambda)=\tfrac12\|\lambda/n-q\|_1$ (every $q\in\mathbb R^d$) (eq. (22)).
--
--   Differences from the source: none.
-- source:
--   Visnevskyi and Mančinska, arXiv:2610.03582v3, Lemma 13, p. 11

import Mathlib
import Definitions.hex_2e.hex_d7.Def_WSSRobust_Observables

noncomputable section

open scoped Matrix Topology
open Filter

namespace WSSRobust

open QAlgorithms QAlgorithms.Schur

/-- Lemma 13 (Spread bound for single-slot operators), arXiv:2610.03582v3, p. 11, eqs. (21)–(22).
For any register `i ∈ [n]` and any state `R` on the remaining `n − 1` registers:
`spread(h^f_i(R)) ≤ ∆(f)` for every real function `f` of the outcome (21); in particular
`spread(h^f_i(R)) ≤ 1/n` for `f(λ) = λ_k/n` and for `f(λ) = ½‖λ/n − q‖₁` with any `q ∈ ℝ^d` (22). -/
theorem lemma_13 {d n : ℕ} (i : Fin n)
    (R : Matrix ({j : Fin n // j ≠ i} → Fin d) ({j : Fin n // j ≠ i} → Fin d) ℂ)
    (hR : IsDensityMatrix R) :
    (∀ f : Partition d n → ℝ, spread (singleSlot f i R) ≤ oneBoxVariation f) ∧
    (∀ k : Fin d, spread (singleSlot (fun lam => estimate lam k) i R) ≤ 1 / (n : ℝ)) ∧
    (∀ q : Fin d → ℝ, spread (singleSlot (fun lam => loss q lam) i R) ≤ 1 / (n : ℝ)) := by sorry

end WSSRobust
