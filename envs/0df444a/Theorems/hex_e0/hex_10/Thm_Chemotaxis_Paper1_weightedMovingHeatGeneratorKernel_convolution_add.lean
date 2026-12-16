-- Prove2me | Theorems.hex_e0.hex_10.Thm_Chemotaxis_Paper1_weightedMovingHeatGeneratorKernel_convolution_add
-- name    : Chemotaxis.Paper1.weightedMovingHeatGeneratorKernel_convolution_add
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:28:04.40861+00:00
-- url     : https://prove2.me/theorems/e01080b1-7646-5382-9fde-f3caee3aea24
-- title:
--   Convolution identity for the moving weighted heat generator kernel
-- statement:
--   Let $\eta\in\mathbb R$ be the exponential weight parameter and $c\in\mathbb R$ the frame speed. Write $b=c-2\eta$ for the drift and $\lambda=\eta^2-c\eta$ for the growth rate. For a positive time $u$, let $g_u(w)=(4\pi u)^{-1/2}\exp(-w^2/(4u))$ be the whole-line heat kernel at displacement $w$. The translated Gaussian Markov kernel is $M_u(x,y)=g_u(x+bu-y)$, and the positive-time generator kernel is $B_u(x,y)=(\partial_w^2+b\partial_w+\lambda)[e^{\lambda u}g_u(w)]$ evaluated at $w=x+bu-y$, where $\partial_w$ denotes differentiation in the displacement. For every pair of positive times $r,q$ and every $x,z\in\mathbb R$, with $y$ the intermediate spatial variable and $dy$ Lebesgue measure,
--
--   $$
--   e^{\lambda q}\int_{\mathbb R} B_r(x,y)M_q(y,z)\,dy=B_{r+q}(x,z).
--   $$
--
--   The identity expresses the generator kernel at the sum of two positive times as the composition of the earlier generator kernel with the translated heat evolution, including the growth factor for the second time interval.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityL2Semigroup.lean, lines 1604-1722, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_41.hex_70.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityL2Semigroup
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.PDE
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace
open scoped Nat NNReal ContDiff
open Chemotaxis
open Chemotaxis.Paper1

theorem Chemotaxis.Paper1.weightedMovingHeatGeneratorKernel_convolution_add
    {eta c r q x z : ℝ} (hr : 0 < r) (hq : 0 < q) :
    weightedMovingHeatGrowth eta c q *
        (∫ y : ℝ,
          weightedMovingHeatGeneratorKernel eta c r x y *
            weightedMovingHeatMarkovKernel eta c q y z) =
      weightedMovingHeatGeneratorKernel eta c (r + q) x z := by sorry
