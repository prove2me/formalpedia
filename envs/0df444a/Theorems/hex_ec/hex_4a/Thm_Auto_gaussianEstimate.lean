-- Prove2me | Theorems.hex_ec.hex_4a.Thm_Auto_gaussianEstimate
-- name    : Auto.gaussianEstimate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:50:43.377037+00:00
-- url     : https://prove2.me/theorems/ec4a44cd-e61d-5219-ba6a-e5ceedc6ddfb
-- title:
--   Auto: gaussian Estimate
-- statement:
--   **Lemma.**
--
--   Let $N\in \mathbb{N}$. Then for $\xi \in \mathbb{R}$, $|\xi|\leq 1$, we have
--
--   $$
--   |(\mathfrak{g}^{-1})^{(N)}(\xi)| \leq C_{\text{L:gaussian-estimate},N},
--   $$
--
--   where $C_{\text{L:gaussian-estimate},N}=e^{\pi} \sum_{l=0}^{\lfloor N/2 \rfloor}
--   \frac{N!}{l!(N-2l)!} 2^{N-2l} \pi^{N-l}$.
--
--   See also `Auto.gaussianEstimate`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10547-L10576
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10547-L10576

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.gaussianEstimate (N : ℕ) (xi : ℝ) (hxi : |xi| ≤ 1) :
    |iteratedDeriv N (fun y : ℝ => (Auto.gaussian y)⁻¹) xi| ≤
      C_gaussianEstimate N := by sorry
