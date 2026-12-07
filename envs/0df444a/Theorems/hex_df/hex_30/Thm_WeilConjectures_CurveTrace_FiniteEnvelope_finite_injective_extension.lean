-- Prove2me | Theorems.hex_df.hex_30.Thm_WeilConjectures_CurveTrace_FiniteEnvelope_finite_injective_extension
-- name    : WeilConjectures.CurveTrace.FiniteEnvelope.finite_injective_extension
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:41.621801+00:00
-- url     : https://prove2.me/theorems/df30693c-212b-5c20-8c2d-6c451e34dad5
-- title:
--   A finite injective module contains an injective hull of a submodule
-- statement:
--   Let $E$ be a finite injective $R$-module, $i:S\to E$ injective, and $j:S\to I$ injective with $I$ injective. There are an injective submodule $T\subseteq E$, an injective $g:T\to I$ and $a:S\to T$ with $g\circ a=j$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory
variable {R : Type} [Ring R] {S E : Type*} [AddCommGroup S] [Module R S]
  [AddCommGroup E] [Module R E] [Finite E] (i : S →ₗ[R] E)

theorem WeilConjectures.CurveTrace.FiniteEnvelope.finite_injective_extension [Module.Injective R E] (hi : Function.Injective i)
    {I : Type*} [AddCommGroup I] [Module R I] [Module.Injective R I]
    (j : S →ₗ[R] I) (hj : Function.Injective j) :
    ∃ (T : Submodule R E) (_ : Module.Injective R T)
      (g : T →ₗ[R] I), Function.Injective g ∧
        ∃ a : S →ₗ[R] T, g.comp a = j := by sorry
