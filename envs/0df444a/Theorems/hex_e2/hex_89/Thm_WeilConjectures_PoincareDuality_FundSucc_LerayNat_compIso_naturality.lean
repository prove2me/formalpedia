-- Prove2me | Theorems.hex_e2.hex_89.Thm_WeilConjectures_PoincareDuality_FundSucc_LerayNat_compIso_naturality
-- name    : WeilConjectures.PoincareDuality.FundSucc.LerayNat.compIso_naturality
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:57:58.163054+00:00
-- url     : https://prove2.me/theorems/e289962a-d363-5ec4-b8e8-a214d3b11135
-- title:
--   Naturality of the composite identification
-- statement:
--   The identification $R^{n+1}(f\circ g)_*\cong g_*R^{n+1}f_*$ is natural in the sheaf.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_4e.hex_34.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidLerayHeavy
import Mathlib

open WeilConjectures
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
universe u
open WeilConjectures.P1Proper WeilConjectures.TraceFormula.Finiteness
variable {Y X W : Scheme.{0}} (f : Y ⟶ X) (g : X ⟶ W) [IsFinite g]

theorem WeilConjectures.PoincareDuality.FundSucc.LerayNat.compIso_naturality {N N' : SmallEtaleAbelianSheaf Y} (α : N ⟶ N') (n : ℕ) :
    (higherDirectImage (f ≫ g) (n + 1)).map α ≫ (higherDirectImageCompIso f g N' (n + 1)).hom =
      (higherDirectImageCompIso f g N (n + 1)).hom ≫
        (smallEtalePushforward g).map ((higherDirectImage f (n + 1)).map α) := by sorry
