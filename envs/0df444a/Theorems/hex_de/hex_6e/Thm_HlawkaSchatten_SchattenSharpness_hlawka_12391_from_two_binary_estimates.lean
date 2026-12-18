-- Prove2me | Theorems.hex_de.hex_6e.Thm_HlawkaSchatten_SchattenSharpness_hlawka_12391_from_two_binary_estimates
-- name    : HlawkaSchatten.SchattenSharpness.hlawka_12391_from_two_binary_estimates
-- status  : Proved
-- author  : @DavidDenisov
-- created : 2026-12-18T01:11:26.385559+00:00
-- url     : https://prove2.me/theorems/de6eb89b-7eb2-572c-a3d3-248b0a7aeddf
-- title:
--   A 123.91 Hlawka bound from two pair estimates at exponents 256 and 256/255
-- statement:
--   Let $E$ be a real normed space. Set $p=256$, $q=256/255$, $h=.41537$, $w=.76/512$, $v=1.64/512$, $\Phi(X)=\|X\|^p$. Let $U_s(X,Y)=(1+s)X-sY$. Assume both of the following.
--
--   For all unit vectors $X,Y\in E$,
--   $$
--    h[\Phi(U_w(X,Y))+\Phi(U_w(Y,X))]
--    +(1-h)[\Phi(U_{-v}(X,Y))+\Phi(U_{-v}(Y,X))]\le 2.
--   $$
--   For all unit vectors $F,G$ in the continuous dual, write
--   $$
--    r(F,G)=\frac{9}{q}\left[\left(\frac{\|10G-F\|}{9}\right)^q-1\right].
--   $$
--   Assume $r(F,G)+r(G,F)\le735.652(2-\|F+G\|)$.
--
--   Then for every triple in $E$,
--   $$
--    \sum_i\|X_i\|-\left\|\sum_i X_i\right\|\le
--    123.91\sum_{i<j}(\|X_i\|+\|X_j\|-\|X_i+X_j\|).
--   $$
--
--   This reduction is motivated by the unrestricted Schatten problem at $p=256$. The Lean theorem proves the implication from the two displayed estimates. The explanation gives their separate analytic verification for arbitrary finite Schatten matrices.
-- source:
--   Matrix Hlawka mission https://prove2.me/missions/49b70bc2-47db-4a02-9c0e-09cb693faab8 • Real symmetric reduction https://prove2.me/theorems/f23e26b6-a96a-4703-a78f-9238713ef33a. New formulation by Codex, drawing on Ezzeri Esa’s Schatten and cyclic definitions and the Prove2Me diagonal campaign.

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Pow.Real

theorem HlawkaSchatten.SchattenSharpness.hlawka_12391_from_two_binary_estimates (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (mix : ∀ X Y : E, ‖X‖ = 1 → ‖Y‖ = 1 →
       (0.41537 : ℝ) * (‖((1:ℝ)+0.76/512) • X - (0.76/512:ℝ) • Y‖^(256:ℝ) +
                        ‖((1:ℝ)+0.76/512) • Y - (0.76/512:ℝ) • X‖^(256:ℝ)) +
       (1-(0.41537 : ℝ)) * (‖((1:ℝ)-1.64/512) • X + (1.64/512:ℝ) • Y‖^(256:ℝ) +
                            ‖((1:ℝ)-1.64/512) • Y + (1.64/512:ℝ) • X‖^(256:ℝ)) ≤ 2)
    (binary : ∀ F G : E →L[ℝ] ℝ, ‖F‖ = 1 → ‖G‖ = 1 →
      (9/(256/255:ℝ))*((‖(10:ℝ) • G-F‖/9)^(256/255:ℝ)-1) +
      (9/(256/255:ℝ))*((‖(10:ℝ) • F-G‖/9)^(256/255:ℝ)-1) ≤
       735.652*(2-‖F+G‖)) (A B C : E) :
    ‖A‖+‖B‖+‖C‖-‖A+B+C‖ ≤
      123.91*((‖A‖+‖B‖-‖A+B‖)+(‖A‖+‖C‖-‖A+C‖)+(‖B‖+‖C‖-‖B+C‖)) := by sorry
