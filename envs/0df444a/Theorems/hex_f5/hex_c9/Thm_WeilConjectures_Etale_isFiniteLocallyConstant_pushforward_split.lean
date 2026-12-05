-- Prove2me | Theorems.hex_f5.hex_c9.Thm_WeilConjectures_Etale_isFiniteLocallyConstant_pushforward_split
-- name    : WeilConjectures.Etale.isFiniteLocallyConstant_pushforward_split
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T19:14:38.718071+00:00
-- url     : https://prove2.me/theorems/f5c983ff-b8eb-5173-bb05-9b81b3d42927
-- title:
--   Pushforward of a finite locally constant sheaf along a split cover
-- statement:
--   For a split cover $\pi:Y\to X$ and a finite locally constant sheaf $H$ on $Y$, $\pi_*H$ is finite locally constant.
-- source:
--   Auxiliary lemma of this formalization (étale sheaves, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_e4.hex_eb.Def_FiniteFields_Etale_FiniteConstantExtension
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers

open WeilConjectures
open WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open scoped ZeroObject
universe u
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{u}}
variable {π : Y ⟶ X}

theorem WeilConjectures.Etale.isFiniteLocallyConstant_pushforward_split (S : SplitCover π) {H : SmallEtaleAbelianSheaf Y}
    (hH : IsFiniteLocallyConstant H) :
    IsFiniteLocallyConstant ((smallEtalePushforward π).obj H) := by sorry
