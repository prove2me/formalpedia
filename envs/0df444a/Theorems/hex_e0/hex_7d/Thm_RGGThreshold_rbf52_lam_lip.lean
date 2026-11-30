-- Prove2me | Theorems.hex_e0.hex_7d.Thm_RGGThreshold_rbf52_lam_lip
-- name    : RGGThreshold.rbf52_lam_lip
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:21:10.456916+00:00
-- url     : https://prove2.me/theorems/e07d275c-a7dc-50e0-806a-0543646d81b6
-- title:
--   The Mills-type ratio $\lambda=\phi/\Phi$ is $1$-Lipschitz
-- statement:
--   Let $\lambda(t)=\phi(t)/\Phi(t)$, where $\phi$ and $\Phi$ are the standard Gaussian density and distribution function. Then for all real $x,y$,
--
--   $$|\lambda(x)-\lambda(y)|\le|x-y| .$$
--
--   Indeed $\lambda'=-\lambda(t+\lambda)\in[-1,0]$, since $0\le\lambda(t+\lambda)\le1$. The Lipschitz bound replaces $\lambda(\alpha_{vi})$ by the edge weight $\lambda(\mp z_p)$ at the cost of $|\alpha_{vi}\pm z_p|=\sqrt d\,|\langle\pi_v(w_v),\pi_v(w_i)\rangle|$.
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (STOC 2027 #822), §4.2, p.12 (the function $\lambda(t)=\phi(t)/\Phi(t)$ of Lemma 4.1)

import Mathlib
import Definitions.hex_c1.hex_3a.Def_RGGThreshold_routeBn

namespace RGGThreshold

theorem rbf52_lam_lip (x y : ℝ) : |millsLam x - millsLam y| ≤ |x - y| := by sorry

end RGGThreshold
