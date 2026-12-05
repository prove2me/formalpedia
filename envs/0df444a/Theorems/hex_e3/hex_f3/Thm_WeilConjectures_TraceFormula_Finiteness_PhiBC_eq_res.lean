-- Prove2me | Theorems.hex_e3.hex_f3.Thm_WeilConjectures_TraceFormula_Finiteness_PhiBC_eq_res
-- name    : WeilConjectures.TraceFormula.Finiteness.PhiBC_eq_res
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:22:07.035259+00:00
-- url     : https://prove2.me/theorems/e3f3f6cf-9f7e-5e36-a66c-48d13feb4339
-- title:
--   The base change map on stalks is a restriction map
-- statement:
--   The map `PhiBC h s' q G` equals the restriction along `phiY h s'` in $\mathrm{Ext}^q$, conjugated by the identifications `pstarIso` and `thetaBC`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_81.hex_19.Def_WeilConjectures_Etale_GabberRestriction
import Definitions.hex_3d.hex_45.Def_WeilConjectures_Etale_StalkBaseChange

open WeilConjectures
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk
open ProLim CohPb
universe u
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f']
  [QuasiSeparated f']

theorem WeilConjectures.TraceFormula.Finiteness.PhiBC_eq_res {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ X') (q : ℕ)
    (G : SmallEtaleAbelianSheaf Y) (w) :
    PhiBC h s' q G w = (GabberAffine.res (phiY h s') ((smallEtalePullback (psh (s' ≫ g) f)).obj G) q
      (w.comp (Ext.mk₀ ((pstarIso _).hom.app G)) (add_zero q))).comp
        (Ext.mk₀ (thetaBC h s' G)) (add_zero q) := by sorry
