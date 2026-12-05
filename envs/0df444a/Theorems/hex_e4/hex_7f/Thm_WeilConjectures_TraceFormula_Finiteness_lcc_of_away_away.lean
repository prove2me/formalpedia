-- Prove2me | Theorems.hex_e4.hex_7f.Thm_WeilConjectures_TraceFormula_Finiteness_lcc_of_away_away
-- name    : WeilConjectures.TraceFormula.Finiteness.lcc_of_away_away
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:00:58.421544+00:00
-- url     : https://prove2.me/theorems/e47f1548-94bd-516c-999d-efad6c6f8584
-- title:
--   Iterated localization
-- statement:
--   For a domain $A$, $a_0\ne0$ and $b\ne0$ in $A_{a_0}$, there is $c\ne0$ in $A$ such that any sheaf finite locally constant over $D(b)\subset\operatorname{Spec}A_{a_0}$ is finite locally constant over $D(c)$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cc.hex_d2.Def_WeilConjectures_TraceFormula_FinitenessDevissageMid

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.TraceFormula.Finiteness.lcc_of_away_away {A : Type} [CommRing A] [IsDomain A] {a0 : A} (ha0 : a0 ≠ 0)
    (b : Localization.Away a0) (hb : b ≠ 0) :
    ∃ c : A, c ≠ 0 ∧ ∀ F : SmallEtaleAbelianSheaf (Spec (.of A)),
      IsFiniteLocallyConstant ((smallEtalePullback (ιAway b)).obj
        ((smallEtalePullback (ιAway a0)).obj F)) →
      IsFiniteLocallyConstant ((smallEtalePullback (ιAway c)).obj F) := by sorry
