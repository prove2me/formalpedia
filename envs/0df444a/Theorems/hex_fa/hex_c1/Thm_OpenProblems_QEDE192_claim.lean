-- Prove2me | Theorems.hex_fa.hex_c1.Thm_OpenProblems_QEDE192_claim
-- name    : OpenProblems.QEDE192.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:58:35.467575+00:00
-- url     : https://prove2.me/theorems/fac1c2a5-5dcc-53f7-9ae0-02df47fe418e
-- title:
--   Hard squares at activity -1: free-strip transfer-matrix eigenvalues are roots of unity
-- statement:
--   For $K\ge1$ let $\mathcal S_K=\{s\subseteq\{1,\dots,K\}: s\text{ has no two consecutive elements}\}$ and $O_K\in\mathbb Z^{\mathcal S_K\times\mathcal S_K}$, $(O_K)_{s,t}=(-1)^{|t|}[s\cap t=\emptyset]$. Prove that for every $K\ge1$ every root of $\det(xI-O_K)$ is a root of unity (equivalently, by Kronecker, all eigenvalues have modulus $1$). Note: $O_K$ itself need not have finite order (Jordan blocks occur, e.g. $K=4$), so the claim is about the spectrum only.
-- source:
--   QED open problem QED-E192, https://floration.github.io/QED/#QED-E192

import Mathlib
import Definitions.hex_3b.hex_6e.Def_QED_E192

namespace OpenProblems.QEDE192
theorem claim : Claim := by sorry
end OpenProblems.QEDE192
