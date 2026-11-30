-- Prove2me | Theorems.hex_f0.hex_07.Thm_OpenProblems_QEDM024_claim
-- name    : OpenProblems.QEDM024.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T09:05:26.082131+00:00
-- url     : https://prove2.me/theorems/f007436a-e27b-411e-936d-d384de9695ae
-- title:
--   Paley spin glass
-- statement:
--   For primes $p\equiv1\pmod4$ let $E_p=\max_{\sigma\in\{\pm1\}^{\mathbb F_p}}\sum_{i<j}\left(\frac{j-i}{p}\right)\sigma_i\sigma_j$. The circulant matrix $Q=\big(\big(\frac{j-i}p\big)\big)_{i,j\in\mathbb F_p}$ is symmetric with eigenvalues $\pm\sqrt p$ (each with multiplicity $\frac{p-1}2$) and $0$, so $E_p\le\frac12p^{3/2}$. (For the Paley graph $P_p$, $\mathrm{surp}(P_p)=\mathrm{maxcut}(P_p)-\frac12|E(P_p)|\le \frac14E_p+\frac p8$.) It is known that $\limsup_p E_p/p^{3/2}=\frac12$: if $(\frac qp)=1$ for all primes $q\le y$, then $\sigma_x=\operatorname{sgn}\cos(2\pi x/p)$ has ratio $\frac12-o_y(1)$; and the same $\sigma$ gives $E_p/p^{3/2}\ge\frac4{\pi^2}\big(2-\frac{\pi^2}8\big)-o(1)\approx0.31$ for every $p$. Determine $\liminf_{p}E_p/p^{3/2}$; in particular, is it $\frac12$? Board target (the Lean Claim): $\liminf_p E_p/p^{3/2}=\tfrac12$, i.e. near-optimal $\sigma$ exist for every large $p\equiv1\pmod 4$.
-- source:
--   QED open problem QED-M024, https://floration.github.io/QED/#QED-M024

import Mathlib
import Definitions.hex_01.hex_79.Def_QED_M024

namespace OpenProblems.QEDM024
theorem claim : Claim := by sorry
end OpenProblems.QEDM024
