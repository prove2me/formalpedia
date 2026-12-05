-- Prove2me | Theorems.hex_fd.hex_95.Thm_WeilConjectures_Etale_openCounitLevels_id_read
-- name    : WeilConjectures.Etale.openCounitLevels_id_read
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T12:12:23.109603+00:00
-- url     : https://prove2.me/theorems/fd9596de-3d98-5e3b-b8c5-96ddc31ba6c5
-- title:
--   The open counit of the identity
-- statement:
--   For a scheme $X$ and each level $\nu$, the open counit $\kappa_{1_X}$ equals the identification $R^0(1_X,1_X)_!\cong(1_X1_X)_*$ (`openFiniteModelHigherZeroIso`), followed by $(1_X1_X)_*=(1_X)_*\cong\mathrm{id}$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.1, p. 213; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, Definition 6.1.2, p. 259. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_3e.hex_d9.Def_WeilConjectures_Etale_FinPointRadHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_d9.hex_c1.Def_WeilConjectures_PoincareDuality_TraceFKQfTracePointModelHeavy
import Mathlib
import Definitions.hex_5b.hex_38.Def_WeilConjectures_Etale_OpenCounitConst

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

theorem WeilConjectures.Etale.openCounitLevels_id_read (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{0}) (ν : ℕ) :
    (openCounitLevels ℓ (𝟙 X)).app ν =
      ((openFiniteModelHigherZeroIso (𝟙 X) (𝟙 X)).hom.app ((CurveTr.Dsh ℓ X).obj ν) :
          (RfShriek.higher (𝟙 X) (𝟙 X) 0).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶ _) ≫
        eqToHom (congrArg (fun g => (smallEtalePushforward g).obj ((CurveTr.Dsh ℓ X).obj ν))
          (Category.comp_id (𝟙 X))) ≫
        (smallEtalePushforwardId X).hom.app ((CurveTr.Dsh ℓ X).obj ν) := by sorry
