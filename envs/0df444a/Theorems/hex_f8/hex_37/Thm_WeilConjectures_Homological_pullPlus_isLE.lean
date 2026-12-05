-- Prove2me | Theorems.hex_f8.hex_37.Thm_WeilConjectures_Homological_pullPlus_isLE
-- name    : WeilConjectures.Homological.pullPlus_isLE
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:10:03.296351+00:00
-- url     : https://prove2.me/theorems/f837b428-85a4-5b2e-b848-38dfb81784cb
-- title:
--   Exact functors preserve boundedness above
-- statement:
--   For an exact $\varphi$ and $K\in D^+$ concentrated in degrees $\le e$, $\varphi^+(K)$ is concentrated in degrees $\le e$.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (an exact functor is computed termwise, hence commutes with cohomology). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1d.hex_11.Def_WeilConjectures_TraceFormula_AdditivityNaturalPull

open WeilConjectures
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (pullPlus)
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]

theorem WeilConjectures.Homological.pullPlus_isLE (φ : A ⥤ B) [φ.Additive] [PreservesFiniteLimits φ] [PreservesFiniteColimits φ]
    (K : DerivedCategory.Plus A) (e : ℤ) [K.IsLE e] : ((pullPlus φ).obj K).IsLE e := by sorry
