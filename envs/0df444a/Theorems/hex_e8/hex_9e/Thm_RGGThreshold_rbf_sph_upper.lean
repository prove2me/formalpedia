-- Prove2me | Theorems.hex_e8.hex_9e.Thm_RGGThreshold_rbf_sph_upper
-- name    : RGGThreshold.rbf_sph_upper
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:04:33.502129+00:00
-- url     : https://prove2.me/theorems/e89ee085-d17f-54c2-9d5a-71e8dd7f35b1
-- title:
--   Upper tail of the sphere law $S_k$ by symmetry
-- statement:
--   Let $k\ge3$, let $y$ be a uniform random point of $S^{k-1}\subset\mathbb R^k$, and let $\Psi_k(t)=\Pr[\sqrt k\,y(1)\le t]$. Then for every real $c$,
--
--   $$\Pr\big[\sqrt k\,y(1)\ge c\big]=\Psi_k(-c).$$
--
--   The law $S_k$ has no atoms and is symmetric, so its upper tails are lower tails of its distribution function. This converts the defining equation $\Pr[Y\ge c_{p,k}]=p$ of the sphere threshold into $\Psi_k(-c_{p,k})=p$.
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (STOC 2027 #822), §4.2, p.13 (the law $S_k$ of $\sqrt k\,y(1)$; used in (8)–(9), p.16, and Lemma 4.5)

import Mathlib
import Definitions.hex_e4.hex_a9.Def_RGGThreshold_gaussCDF
import Definitions.hex_0f.hex_b8.Def_RGGThreshold_sphCDF

namespace RGGThreshold

theorem rbf_sph_upper (k : ℕ) (hk : 3 ≤ k) (c : ℝ) :
    (RGGDetect.unifSphere k).real {y | c ≤ Real.sqrt k * firstCoord y} = sphCDF k (-c) := by sorry

end RGGThreshold
