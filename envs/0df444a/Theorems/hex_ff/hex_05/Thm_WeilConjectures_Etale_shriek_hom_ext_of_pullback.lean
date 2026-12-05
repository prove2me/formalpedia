-- Prove2me | Theorems.hex_ff.hex_05.Thm_WeilConjectures_Etale_shriek_hom_ext_of_pullback
-- name    : WeilConjectures.Etale.shriek_hom_ext_of_pullback
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:58:25.225155+00:00
-- url     : https://prove2.me/theorems/ff05b87f-df37-514e-b369-7c105157bc75
-- title:
--   Maps out of an extension by zero are determined by their restriction
-- statement:
--   Let $\sigma:U\to X$ be an open immersion, $M$ a sheaf on $U$, $N$ a sheaf on $X$ and $f,g:\sigma_!M\to N$. If $\sigma^*f=\sigma^*g$, then $f=g$ (adjunction $\sigma_!\dashv\sigma^*$).
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.1, p. 213. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.Etale.shriek_hom_ext_of_pullback {U X : Scheme.{0}} (σ : U ⟶ X) [IsOpenImmersion σ]
    {M : SmallEtaleAbelianSheaf U} {N : SmallEtaleAbelianSheaf X} (f g : (shriek σ).obj M ⟶ N)
    (h : (smallEtalePullback σ).map f = (smallEtalePullback σ).map g) : f = g := by sorry
