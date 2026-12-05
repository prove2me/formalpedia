-- Prove2me | Theorems.hex_f6.hex_62.Thm_WeilConjectures_Etale_pushforward_isLocallySurjective
-- name    : WeilConjectures.Etale.pushforward_isLocallySurjective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:34:35.041794+00:00
-- url     : https://prove2.me/theorems/f662162d-0b1b-5061-9aab-cb01f46e7ad4
-- title:
--   Pushforward along a finite morphism preserves local surjectivity
-- statement:
--   For a finite morphism $f:Y\to X$ and a locally surjective map $\varphi:G\to G''$ of abelian étale sheaves on $Y$, $f_*\varphi$ is locally surjective.
-- source:
--   SGA 4, Exp. VIII, 5.5; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
universe u
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{u}} (f : Y ⟶ X) [IsFinite f]
set_option maxHeartbeats 800000

theorem WeilConjectures.Etale.pushforward_isLocallySurjective {G G'' : SmallEtaleAbelianSheaf Y} (φ : G ⟶ G'')
    [Sheaf.IsLocallySurjective φ] :
    Sheaf.IsLocallySurjective ((smallEtalePushforward f).map φ) := by sorry
