-- Prove2me | Theorems.hex_ea.hex_31.Thm_FourBlockIP350_NF_graver_l1
-- name    : FourBlockIP350.NF.graver_l1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:12:15.948878+00:00
-- url     : https://prove2.me/theorems/ea31ed72-4ad1-5114-80d2-a6d5296e3482
-- title:
--   Graver elements of generalized $n$-fold matrices have $\\ell_1$-norm at most $G(K,\\Delta)$
-- statement:
--   Let $Q$ be a generalized $n$-fold matrix with $n$ bricks: brick $i$ contributes a $K\times K$ global block $B_i$ (acting on the $K$ shared linking rows) and a $K\times K$ local block $D_i$ (acting on its own $K$ rows). Assume every entry of every block has absolute value at most $\Delta$.
--
--   Let $g\in\mathbb Z^{nK}$ be a Graver element of $Q$: $Qg=0$, $g\
--   eq 0$, and no nonzero $h$ with $Qh=0$ is conformal to $g$ (that is, $h_jg_j\ge0$ and $|h_j|\le|g_j|$ for all $j$) unless $h=g$. Then
--   $$\|g\|_1\;\le\;G(K,\Delta)=\bigl(2K\cdot K\Delta\, g_1(K,\Delta)+1\bigr)^K g_1(K,\Delta),\qquad g_1(K,\Delta)=K(2K\Delta+1)^K .$$
--
--   The bound does not depend on $n$. It is the step-length bound of the Graver-best augmentation algorithm for generalized $n$-fold integer programs, which is the black box of Theorem 2.8.
--
--   **Formalization Note** `Q.Bounded Δ` bounds all entries of all blocks; conformality is `Conformal h g` from the mission's Decomposition definitions; `l1` and `graverBound` come from `Def_FourBlockIP350_NF_GraverBounds`.
-- source:
--   Eisenbrand–Hunkenschröder–Klein, Faster algorithms for integer programs with block structure (ICALP 2018, arXiv:1802.06289), Lemmas 2–3 (Graver norm bound for generalized n-fold matrices via Steinitz); black box of Theorem 2.8, 'A Fixed-Parameter Algorithm for 4-Block Integer Programming' (STOC 2027 #350), p. 5

import Mathlib
import Definitions.hex_00.hex_49.Def_FourBlockIP350_NF_GraverBounds

namespace FourBlockIP350.NF
open FourBlockIP350.Main
open scoped BigOperators

theorem graver_l1 {K n Δ : ℕ} (Q : NFold K n) (hQ : Q.Bounded Δ) (g : LocalCol K n → ℤ)
    (hg : Q.matrix.mulVec g = 0) (hne : g ≠ 0)
    (hmin : ∀ h : LocalCol K n → ℤ, h ≠ 0 → Q.matrix.mulVec h = 0 → Conformal h g → h = g) :
    l1 g ≤ graverBound K Δ := by sorry

end FourBlockIP350.NF
