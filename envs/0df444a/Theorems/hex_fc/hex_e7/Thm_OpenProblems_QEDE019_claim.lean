-- Prove2me | Theorems.hex_fc.hex_e7.Thm_OpenProblems_QEDE019_claim
-- name    : OpenProblems.QEDE019.claim
-- status  : Proved
-- author  : @floration
-- created : 2026-11-28T10:55:52.189166+00:00
-- url     : https://prove2.me/theorems/fce70177-ac44-470e-8185-cdfd0bc2bc22
-- title:
--   Period-doubling torus bundles
-- statement:
--   Let $W_n\in\{a,b\}^{2^n}$ be the length-$2^n$ prefix of the fixed point of $a\mapsto ab,\ b\mapsto aa$ ($n\ge1$). Let $\phi_n\in SL_2(\mathbb{Z})$ be the product obtained from $W_n$ via $a\mapsto R=\begin{pmatrix}1&1\\0&1\end{pmatrix}$, $b\mapsto L=\begin{pmatrix}1&0\\1&1\end{pmatrix}$, and let $M_n$ be the once-punctured torus bundle with monodromy $\phi_n$ (hyperbolic since $W_n$ contains both letters). Prove that $\lim_{n\to\infty}\mathrm{vol}(M_n)/2^n$ exists.
-- source:
--   QED open problem QED-E019, https://floration.github.io/QED/#QED-E019

import Mathlib
import Definitions.hex_97.hex_6c.Def_QED_E019

namespace OpenProblems.QEDE019
theorem claim : Claim := by sorry
end OpenProblems.QEDE019
