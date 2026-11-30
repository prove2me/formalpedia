-- Prove2me | Theorems.hex_ed.hex_ce.Thm_OpenProblems_QEDM093_claim
-- name    : OpenProblems.QEDM093.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:51:46.251882+00:00
-- url     : https://prove2.me/theorems/edce6854-3ef8-4a3e-81a7-e2865463ed5b
-- title:
--   Forced Navier–Stokes blow-up at a no-slip wall
-- statement:
--   Let $\mathbb R^3_+=\{x_3>0\}$. Claim: for every $\nu>0$ there are $T>0$, $f\in C^\infty_c(\overline{\mathbb R^3_+}\times(0,\infty);\mathbb R^3)$ and a solution $(u,p)$ of $\partial_t u-\nu\Delta u+(u\cdot\nabla)u+\nabla p=f$, $\nabla\cdot u=0$ in $\mathbb R^3_+\times(0,T)$, $u|_{x_3=0}=0$, $u(\cdot,0)=0$, with $u,p\in C^\infty(\overline{\mathbb R^3_+}\times[0,T))$, $\sup_{t<T}\|u(t)\|_{L^2(\mathbb R^3_+)}<\infty$, $p(\cdot,t)$ bounded on $\overline{\mathbb R^3_+}$ for each $t<T$, and $\sup_{t<T}\|u(t)\|_{L^\infty}=\infty$, such that $u$ stays bounded on $\{x_3>r\}\times[0,T)$ for every $r>0$ and on $\{\max(|x_1|,|x_2|)>R_0\}\times[0,T)$ for some $R_0$ (so all singular points lie on a bounded part of the wall). Prove or disprove (a disproof shows that for some $\nu>0$ no such boundary blow-up exists).
-- source:
--   QED open problem QED-M093, https://floration.github.io/QED/#QED-M093

import Mathlib
import Definitions.hex_ae.hex_ef.Def_QED_M093

namespace OpenProblems.QEDM093
theorem claim : Claim := by sorry
end OpenProblems.QEDM093
