-- Prove2me | Theorems.hex_f3.hex_05.Thm_NullConeJT_dressed_metric_pullback
-- name    : NullConeJT.dressed_metric_pullback
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T04:54:50.043471+00:00
-- url     : https://prove2.me/theorems/f3056f74-6236-5ab4-a46d-b8af0e2c6fcf
-- title:
--   JT gravity §2.1 — Diffeomorphism invariance of the dressed metric
-- statement:
--   Let $f$ be a smooth change of spacetime coordinates, $X$ the original observer embedding, and $X'$ the embedding associated with the transformed boundary data. Assume $X'=f^{-1}circ X$. Then pulling $f^*g$ back along $X'$ gives the same bilinear form on every pair of tangent vectors as pulling $g$ back along $X$. The theorem allows a general bilinear field $g$. The construction of the observer embedding enters through the displayed transformation law.
-- source:
--   Chandrasekaran, arXiv:2611.34924v1, §2.1, Eq. (2.1). https://arxiv.org/html/2611.34924v1#S2.E1

import Mathlib.Geometry.Manifold.MFDeriv.Basic

open scoped Manifold

theorem NullConeJT.dressed_metric_pullback
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)
    {M S : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace S] [ChartedSpace K S]
    (f : M ≃ M) (X Xchanged : S → M)
    (covariant : Xchanged = (f.symm : M → M) ∘ X)
    (df : MDifferentiable I I (f : M → M)) (dXchanged : MDifferentiable J I Xchanged)
    (g : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (x : S) (v w : TangentSpace J x) :
    let pullF := fun (p : M) (a b : TangentSpace I p) =>
      g (f p) (mfderiv I I (f : M → M) p a) (mfderiv I I (f : M → M) p b)
    pullF (Xchanged x) (mfderiv J I Xchanged x v) (mfderiv J I Xchanged x w) =
      g (X x) (mfderiv J I X x v) (mfderiv J I X x w) := by sorry
