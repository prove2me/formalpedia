-- Prove2me | Theorems.hex_f0.hex_83.Thm_WeilConjectures_Etale_LocConstU_H0Equiv_pullbackH
-- name    : WeilConjectures.Etale.LocConstU.H0Equiv_pullbackH
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T04:45:33.927955+00:00
-- url     : https://prove2.me/theorems/f0837c1f-99d4-5deb-ba4b-a05c20e79f2a
-- title:
--   $H^0$ of a constant sheaf is locally constant functions, compatibly with pullback
-- statement:
--   Let $g:Y'\to Y$ be a morphism of schemes (universe $0$) and $A$ an abelian group. Under the identifications of $H^0(Y_{ét},\underline A)$ and $H^0(Y'_{ét},\underline A)$ with locally constant $A$-valued functions, the pullback map along $g$ is composition with the underlying continuous map of $g$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a0.hex_d2.Def_WeilConjectures_Etale_LocallyConstantFunctionsComplement

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.LocConstU
open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {Y Y' : Scheme.{0}} (g : Y' ⟶ Y) (A : Ab.{1})

theorem WeilConjectures.Etale.LocConstU.H0Equiv_pullbackH (x : SmallEtaleCohomology Y (const Y A) 0) :
    H0Equiv Y' A (pullbackH g A 0 x) = (H0Equiv Y A x).comap g.base.hom := by sorry
