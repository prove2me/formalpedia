-- Prove2me | Theorems.hex_e0.hex_aa.Thm_WeilConjectures_Etale_stageSec_bcComp
-- name    : WeilConjectures.Etale.stageSec_bcComp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T15:29:57.612041+00:00
-- url     : https://prove2.me/theorems/e0aaab35-78fc-5eaa-96a2-019115ee9152
-- title:
--   Compatibility of `stageSec` with iterated base change
-- statement:
--   For an étale $Y$-scheme $W$ and $\pi:T\to W$, `stageSec W π` followed by the base change comparison for $T\to W\to Y$ equals the canonical section of $T$ followed by the base change of `stageDiag W`.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b9.hex_bb.Def_WeilConjectures_Etale_SubsingletonH1OfIsLimitDefs

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.P1Proper.Torsor0A5G
open WeilConjectures.Etale.CohPb
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u

theorem WeilConjectures.Etale.stageSec_bcComp {Y : Scheme.{u}} (W : Y.Etale) {T : Scheme.{u}} (π : T ⟶ W.left) :
    stageSec W π ≫ (bcComp π W.hom).hom.app W =
      WeilConjectures.Etale.GabberAffine.tZ π ≫ (smallEtaleBaseChange π).map (stageDiag W) := by sorry
