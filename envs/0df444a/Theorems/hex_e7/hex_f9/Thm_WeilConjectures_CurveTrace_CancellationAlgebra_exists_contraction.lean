-- Prove2me | Theorems.hex_e7.hex_f9.Thm_WeilConjectures_CurveTrace_CancellationAlgebra_exists_contraction
-- name    : WeilConjectures.CurveTrace.CancellationAlgebra.exists_contraction
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:40.246939+00:00
-- url     : https://prove2.me/theorems/e7f95e0d-f4f0-5399-bc13-7fb400289cf2
-- title:
--   A partial contraction with finite defect
-- statement:
--   Let $I$ be an injective $R$-module (universe $1$), $T\subseteq I$ a finite submodule with a retraction $r:I\to T$, and $d:I\to N$ with $\ker d\subseteq T$. There is $h:N\to I$ with $h\,d\,h=h$ and $\operatorname{id}-h\,d$ of finite image.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory
variable {R : Type} [Ring R] (I : ModuleCat.{1} R) (T : Submodule R I)
  (r : I →ₗ[R] T) (hr : r.comp T.subtype = LinearMap.id)
variable (N : ModuleCat.{1} R) (d : I →ₗ[R] N) (hk : LinearMap.ker d ≤ T)
include r hr hk

theorem WeilConjectures.CurveTrace.CancellationAlgebra.exists_contraction [Module.Injective R I] [Finite T] :
    ∃ h : N →ₗ[R] I, h.comp (d.comp h) = h ∧ Finite (LinearMap.id - h.comp d).range := by sorry
