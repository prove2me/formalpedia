-- Prove2me | Theorems.hex_e8.hex_e1.Thm_WeilConjectures_TraceFormula_Additivity_pullQIso_eq_mapPlusQIso
-- name    : WeilConjectures.TraceFormula.Additivity.pullQIso_eq_mapPlusQIso
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:09:55.116156+00:00
-- url     : https://prove2.me/theorems/e8e18f13-bc3c-5815-add5-af00db3e388a
-- title:
--   Two descriptions of an exact functor on bounded-below derived categories agree
-- statement:
--   For an exact functor $P:C\to C'$ of abelian categories with derived categories and a bounded-below complex $L$, the isomorphism `pullQIso P L` (from `AdditivityNaturalPull`) equals `mapPlusQIso P L` (from `AdditivityLocClosed`): both identify $P$ applied to the image of $L$ with the image of $P(L)$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1b.hex_94.Def_WeilConjectures_TraceFormula_AdditivityLocClosed
import Definitions.hex_1d.hex_11.Def_WeilConjectures_TraceFormula_AdditivityNaturalPull

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Additivity
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open WeilConjectures.TraceFormula.Proj
variable {C C' D : Type*} [Category* C] [Category* C'] [Category* D] [Abelian C] [Abelian C']
  [Abelian D] [HasDerivedCategory C] [HasDerivedCategory C'] [HasDerivedCategory D]
  (P : C ⥤ C') [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
set_option backward.isDefEq.respectTransparency false
omit [HasDerivedCategory D]

theorem WeilConjectures.TraceFormula.Additivity.pullQIso_eq_mapPlusQIso (L : CochainComplex.Plus C) : pullQIso P L = mapPlusQIso P L := by sorry
