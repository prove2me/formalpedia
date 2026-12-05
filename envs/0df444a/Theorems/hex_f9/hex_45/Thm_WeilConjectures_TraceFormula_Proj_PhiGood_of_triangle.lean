-- Prove2me | Theorems.hex_f9.hex_45.Thm_WeilConjectures_TraceFormula_Proj_PhiGood_of_triangle
-- name    : WeilConjectures.TraceFormula.Proj.PhiGood.of_triangle
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:01:05.819605+00:00
-- url     : https://prove2.me/theorems/f9451dd0-2832-56b5-911e-089600787a00
-- title:
--   A good property is stable under extensions
-- statement:
--   In a triangulated category, if the outer terms of a distinguished triangle are $\Phi$-good, so is the middle term.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_fe.hex_d2.Def_WeilConjectures_TraceFormula_TriangulatedHomBijectivity

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Proj
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
variable {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [HasZeroObject 𝒞] [HasZeroObject 𝒟]
  [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ] [Preadditive 𝒞] [Preadditive 𝒟]
  [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive]
  [Pretriangulated 𝒞] [Pretriangulated 𝒟]
  (Φ : 𝒞 ⥤ 𝒟) [Φ.CommShift ℤ] [Φ.IsTriangulated] (V : 𝒞)
variable {Φ V}

theorem WeilConjectures.TraceFormula.Proj.PhiGood.of_triangle (T : Triangle 𝒞) (hT : T ∈ distTriang 𝒞) (h₁ : ΦGood Φ V T.obj₁)
    (h₃ : ΦGood Φ V T.obj₃) : ΦGood Φ V T.obj₂ := by sorry
