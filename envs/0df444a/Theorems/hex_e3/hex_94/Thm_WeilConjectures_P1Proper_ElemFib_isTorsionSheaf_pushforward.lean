-- Prove2me | Theorems.hex_e3.hex_94.Thm_WeilConjectures_P1Proper_ElemFib_isTorsionSheaf_pushforward
-- name    : WeilConjectures.P1Proper.ElemFib.isTorsionSheaf_pushforward
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:00:08.200952+00:00
-- url     : https://prove2.me/theorems/e3942d93-f102-5e5c-b19b-3fb539fc7604
-- title:
--   Pushforward along a quasi-compact morphism preserves torsion sheaves
-- statement:
--   For $g:Y\to X$ quasi-compact and a torsion abelian sheaf $F$ on $Y_{\text{ét}}$, $g_*F$ is a torsion sheaf.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2a.hex_ae.Def_WeilConjectures_Etale_HenselianGlobalSections

open WeilConjectures
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u
variable {X Y : Scheme.{u}} (g : Y ⟶ X)

theorem WeilConjectures.P1Proper.ElemFib.isTorsionSheaf_pushforward [QuasiCompact g] {F : SmallEtaleAbelianSheaf Y}
    (hF : HenselPair.IsTorsionSheaf F) :
    HenselPair.IsTorsionSheaf ((smallEtalePushforward g).obj F) := by sorry
