-- Prove2me | Theorems.hex_dc.hex_dd.Thm_WeilConjectures_Etale_thetaZero
-- name    : WeilConjectures.Etale.thetaZero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T11:33:48.70416+00:00
-- url     : https://prove2.me/theorems/dcdd08c1-626f-58ee-9de9-a290a072525a
-- title:
--   The degree-zero identification $R^0(i,r)_!\Lambda\cong r_*i_!\Lambda$ for a finite model
-- statement:
--   For an open $i$ and a finite $r$, the identification $R^0(i,r)_!\Lambda\cong R^0r_*i_!\Lambda$ followed by $R^0r_*\cong r_*$ is read through $Rr_*$ of $i_!\Lambda[0]$ and the exact comparisons.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.8, pp. 216–217; Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.20.2 (tag 05TI), p. 71 (right derived functors computed on injective resolutions). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Mathlib
import Definitions.hex_4c.hex_d8.Def_WeilConjectures_Etale_OpenExchangeDegreeZeroCoreDefs

attribute [local instance] WeilConjectures.Etale.sq10dShriekLimits

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open private WeilConjectures.PoincareDuality.TraceFK.singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat
local notation "Sp" => DerivedCategory.Plus.singleFunctor
local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "sH" => WeilConjectures.PoincareDuality.TraceFK.singleHomology
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.thetaZero {U M Y : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsFinite r]
    (Λ : SmallEtaleAbelianSheaf U) :
    (shriekHigherNatIso i r (2 * 0)).hom.app Λ ≫ (higherDirectImageZeroIso r).hom.app ((shriek i).obj Λ) =
      (Hp _ ((2 * 0 : ℕ) : ℤ)).map ((derivedPush r).map ((exactPlusSingleNatIso (shriek i) 0).hom.app Λ) ≫
        (rightDerivedExactNatIso (smallEtalePushforward r)).hom.app ((Sp _ 0).obj ((shriek i).obj Λ)) ≫
        (exactPlusSingleNatIso (smallEtalePushforward r) 0).hom.app ((shriek i).obj Λ)) ≫
      (sH ((2 * 0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Y)).hom.app
        ((smallEtalePushforward r).obj ((shriek i).obj Λ)) := by sorry
