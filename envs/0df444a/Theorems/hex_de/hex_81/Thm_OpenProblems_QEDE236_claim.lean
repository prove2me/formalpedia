-- Prove2me | Theorems.hex_de.hex_81.Thm_OpenProblems_QEDE236_claim
-- name    : OpenProblems.QEDE236.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T07:42:21.073189+00:00
-- url     : https://prove2.me/theorems/de81d93f-391e-463a-95ad-90959b56668d
-- title:
--   Ballistic transport for the Thue–Morse quantum walk
-- statement:
--   For $\gamma\in(0,\pi/2)$ let $R_\gamma=\begin{pmatrix}\cos\gamma&-\sin\gamma\\ \sin\gamma&\cos\gamma\end{pmatrix}$. Let $x\in\{0,1\}^{\mathbb Z}$ be the two-sided Thue--Morse sequence $x_n=t_n$ ($n\ge0$), $x_n=t_{-n-1}$ ($n<0$), where $t_n=s_2(n)\bmod 2$. On $\ell^2(\mathbb Z)\otimes\mathbb C^2$ let $U=SC$, $(C\psi)(n)=R_{\gamma_{x_n}}\psi(n)$ with fixed $\gamma_0\neq\gamma_1$ in $(0,\pi/2)$, and $S$ shifting the first component by $+1$ and the second by $-1$. For $\psi_0=\delta_0\otimes e_1$ let $\tilde\beta^+=\limsup_{T\to\infty}\frac{\log\big(\frac1T\sum_{t<T}\sum_n|n|^2\|(U^t\psi_0)(n)\|^2\big)}{2\log T}$. It is known that $\tilde\beta^+\ge 1/2$. Decide whether $\tilde\beta^+=1$.
-- source:
--   QED open problem QED-E236, https://floration.github.io/QED/#QED-E236

import Mathlib
import Definitions.hex_46.hex_8d.Def_QED_E236

namespace OpenProblems.QEDE236
theorem claim : Claim := by sorry
end OpenProblems.QEDE236
