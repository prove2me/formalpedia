-- Prove2me | Theorems.hex_ff.hex_eb.Thm_WeilConjectures_Etale_isIso_of_openClosed
-- name    : WeilConjectures.Etale.isIso_of_openClosed
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:56:42.399088+00:00
-- url     : https://prove2.me/theorems/ffebc7de-3495-5441-8f68-a3fc274c7abb
-- title:
--   A morphism of étale sheaves is an isomorphism if it is on an open subscheme and on its closed complement
-- statement:
--   Let $i:Z\to X$ be a closed immersion with open complement $j$. A morphism $f$ of abelian sheaves on the small étale site of $X$ whose restriction to the complement of $Z$ and whose pullback $i^*f$ are isomorphisms is an isomorphism.
-- source:
--   Standard (gluing along an open and its closed complement). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_5f.hex_cd.Def_FiniteFields_Etale_CohomologyComplement
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek

open WeilConjectures
open WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
set_option backward.isDefEq.respectTransparency.types false
variable {Z X : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]

theorem WeilConjectures.Etale.isIso_of_openClosed {A B : SmallEtaleAbelianSheaf X} (f : A ⟶ B)
    [h₁ : IsIso ((restr (jCompl i)).map f)] [h₂ : IsIso ((smallEtalePullback i).map f)] :
    IsIso f := by sorry
