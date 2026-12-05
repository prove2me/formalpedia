-- Prove2me | Theorems.hex_f4.hex_a7.Thm_WeilConjectures_PoincareDuality_TraceFK_freeTerminal_pullback
-- name    : WeilConjectures.PoincareDuality.TraceFK.freeTerminal_pullback
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:23.467062+00:00
-- url     : https://prove2.me/theorems/f4a7363b-419c-5e69-9d50-41a47f815b43
-- title:
--   The free sheaf on the terminal object under pullback
-- statement:
--   The identification of the free sheaf on the terminal object with the constant sheaf $\mathbb Z$ commutes with pullback.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_59.hex_ed.Def_WeilConjectures_Etale_FreeTerminal
import Definitions.hex_81.hex_19.Def_WeilConjectures_Etale_GabberRestriction

open WeilConjectures WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
open WeilConjectures.Etale.GabberAffine

theorem WeilConjectures.PoincareDuality.TraceFK.freeTerminal_pullback {X Y : Scheme.{0}} (f : Y ⟶ X) :
    tau f ≫ (smallEtalePullback f).map
      (freeSheafTerminalIso (smallEtaleSiteTopology X) (termIsTerminal X)).hom ≫
      (constIso f (AddCommGrpCat.of (ULift.{1} ℤ))).hom =
    (freeSheafTerminalIso (smallEtaleSiteTopology Y) (termIsTerminal Y)).hom := by sorry
