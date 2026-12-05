-- Prove2me | Theorems.hex_dd.hex_55.Thm_WeilConjectures_Etale_ProperBaseChangeP1_surjective_unitTopX_of_mono
-- name    : WeilConjectures.Etale.ProperBaseChangeP1.surjective_unitTopX_of_mono
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:22:02.799854+00:00
-- url     : https://prove2.me/theorems/dd55ecef-0017-5456-a618-0e8aa5703a0f
-- title:
--   Surjectivity on global sections along a subscheme passes to subsheaves
-- statement:
--   Let $i:Z\to X$ (universe $u$) be such that every open containing its image is all of $X$, and $\varphi:F\to G$ a monomorphism of abelian sheaves on $X_{ét}$. If the unit map $F(X)\to(i^{*}F)(Z)$ on global sections is surjective for $G$, it is surjective for $F$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c8.hex_ab.Def_WeilConjectures_Etale_ProperBaseChangeP1Generic

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.ProperBaseChangeP1
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
universe u
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {X Z : Scheme.{u}} (i : Z ⟶ X)

theorem WeilConjectures.Etale.ProperBaseChangeP1.surjective_unitTopX_of_mono (hZ : OpenNbhdTotal i) {F G : SmallEtaleAbelianSheaf X}
    (φ : F ⟶ G) [Mono φ] (hG : Function.Surjective (unitTopX i G)) :
    Function.Surjective (unitTopX i F) := by sorry
