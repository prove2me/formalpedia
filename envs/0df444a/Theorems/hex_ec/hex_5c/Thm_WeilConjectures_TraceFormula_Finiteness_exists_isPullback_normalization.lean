-- Prove2me | Theorems.hex_ec.hex_5c.Thm_WeilConjectures_TraceFormula_Finiteness_exists_isPullback_normalization
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_isPullback_normalization
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:28.754799+00:00
-- url     : https://prove2.me/theorems/ec5cffe1-ac8e-5df9-865f-0197e915b893
-- title:
--   Normalization commutes with smooth base change
-- statement:
--   Given a pullback square $X'\to X$ over $g:Y'\to Y$ with $g$ smooth and $f,f'$ quasi-compact and quasi-separated, there is a map of normalizations $\Psi$ making the square of normalizations cartesian and compatible with the maps from $X'$ and $X$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false
universe u

theorem WeilConjectures.TraceFormula.Finiteness.exists_isPullback_normalization {X X' Y Y' : Scheme.{u}} {w : X' ⟶ X} {f' : X' ⟶ Y'}
    {f : X ⟶ Y} {g : Y' ⟶ Y} (sq : IsPullback w f' f g) [Smooth g] [QuasiCompact f]
    [QuasiSeparated f] [QuasiCompact f'] [QuasiSeparated f'] :
    ∃ Ψ : f'.normalization ⟶ f.normalization,
      IsPullback Ψ f'.fromNormalization f.fromNormalization g ∧
        f'.toNormalization ≫ Ψ = w ≫ f.toNormalization := by sorry
