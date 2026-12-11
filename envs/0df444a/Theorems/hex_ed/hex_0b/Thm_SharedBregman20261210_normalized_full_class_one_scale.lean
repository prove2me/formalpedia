-- Prove2me | Theorems.hex_ed.hex_0b.Thm_SharedBregman20261210_normalized_full_class_one_scale
-- name    : SharedBregman20261210.normalized_full_class_one_scale
-- status  : Open
-- author  : @Somehow
-- created : 2026-12-10T20:43:00.296988+00:00
-- url     : https://prove2.me/theorems/ed0bd6d7-2686-5b33-96cd-ed5a8ef541a4
-- title:
--   One entropy scale attains the exact shared rate for a normalized interval of loss scales
-- statement:
--   For all positive entropy mixtures whose weights sum to one and whose scales lie in $[a,b]\subset(0,1)$, fix any common entropy penalty weight $\lambda>0$. There is a single-scale design $p/(1-cu)$ that attains the unrestricted common minimax rate. The pure endpoint losses provide the two envelopes. The statement holds with the worst state in the interior and with the worst state at the center.
--
--   ## Proof using the two-scale threshold and the center regime
--
--   For positive mixtures with unit total weight and scales in $[a,b]$, the extreme curvatures are $K_a(u)=a/(1-au)$ and $K_b(u)=b/(1-bu)$, since $K_a$ increases with its scale. The cases $a=b$ and $a<b$ give, respectively, zero spread and positive spread. For $a=b$, choose $v=K_a$.
--
--   For $a<b$, put $S=a+b$, $P=ab$, $D=b-a$, $d_0=(1-a)(1-b)$ and $s=1-u$. The relative spread of the pure endpoint envelopes is $D/F_\lambda(s)$, where
--
--   $$
--   F_\lambda(s)=(S-2P)(1+2\lambda)+2P(1+\lambda)s+2\lambda d_0/s.
--   $$
--
--   It is maximized at $s_*=\min\{1,\sqrt{\lambda d_0/[P(1+\lambda)]}\}$. In the interior case the normalized class has the same envelopes as the two-scale weight interval of half-width $1/2$. The threshold $(b-a)/(2(2-a-b))$ is strictly below $1/2$. The interior two-scale theorem thus supplies a design.
--
--   A center worst state occurs only if $S<1$ and $\lambda\ge\lambda_c=P/(1-S)$. At $\lambda_c$ take $p=S/2$, $c=(a^2+b^2)/S$, and let $R=D/(S+2\lambda_c)$. The two curvature band bounds are
--
--   $$
--    (1-R)v\le K_a+R\lambda_c/(1-u),\qquad
--    K_b\le (1+R)v+R\lambda_c/(1-u),\qquad v=p/(1-cu).
--   $$
--
--   The two sides agree in value and first derivative at $u=0$, by the center formula for $R$ and stationarity at the transition to the center. Thus $c$ is the weighted mean of $a$ and $1$ with weights $a$ and $R\lambda_c$. Also $b$ is the weighted mean of $c$ and $1$ with weights $(1+R)p$ and $R\lambda_c$. Convexity of $q\mapsto (1-qu)^{-1}$ gives the two inequalities, respectively.
--
--   For $\lambda\ge\lambda_c$, the target is $R(\lambda)=D/(S+2\lambda)$. The same candidate works, since $R(\lambda)(v+\lambda/(1-u))$ is nondecreasing in $\lambda$ for each $u<1$. Its derivative has the sign of $S/(1-u)-2v(u)$, which is nonnegative by $c\le1$. The allowable absolute curvature mismatch therefore grows relative to the critical case. The endpoint envelopes then certify feasibility for every mixture in the class.
-- source:
--   Exact Minimax Geometry and Stepsize Design for Scalar Bregman Proximal Gradient, v7 (10 December 2026). Contribution 3, A shared geometry with one entropy scale. The interior case uses the two-scale threshold. The center case is given below.

import Definitions.hex_a0.hex_2d.Def_SharedBregman20261210_Curvature

open SharedBregman20261210

theorem SharedBregman20261210.normalized_full_class_one_scale
    (a b penalty : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (hpenalty : 0 < penalty) :
    let B := entropyPenalty penalty
    let R := sSup (spread (kernel a) (kernel b) B '' domain)
    oneScaleAt (kernel a) (kernel b) B R := by sorry
