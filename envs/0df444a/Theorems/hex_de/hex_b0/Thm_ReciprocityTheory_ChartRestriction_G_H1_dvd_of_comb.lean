-- Prove2me | Theorems.hex_de.hex_b0.Thm_ReciprocityTheory_ChartRestriction_G_H1_dvd_of_comb
-- name    : ReciprocityTheory.ChartRestriction.G.H1.dvd_of_comb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T07:23:54.064385+00:00
-- url     : https://prove2.me/theorems/deb0cdc1-0b21-5b23-95d8-1bb52c6f24d3
-- title:
--   H1: dvd of comb
-- statement:
--   The H1 construction uses the dvd of comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FirstCohomology/LevelFrameOfLaws.lean#L181-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FirstCohomology/LevelFrameOfLaws.lean#L181-L232

import Definitions.hex_7b.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCHyp
import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_80.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_GenCalc
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_a8.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_LevelFrameOfLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.H1
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
  TensorProduct
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]

theorem ReciprocityTheory.ChartRestriction.G.H1.dvd_of_comb {ϖ : V} (hϖ : Irreducible ϖ) (D : DegPre V) (F : Type) [Field F] [Algebra (FractionRing V) F]
    (v : AddValuation F (WithTop ℚ)) (hv : ValOver ϖ F v) {K : Type} [Fintype K] {φ : K → (D.P.A.left ⟶ D.P.A.left)}
    {ε : K → ℤ} (σ : LB.Sec (LB.LinComb D.P.L φ ε)) {n : ℕ} (τ : Fin n → LB.Sec (LB.LinComb D.P.L φ ε)) (b : Fin n → F)
    (hb : ∀ i, 0 < v (b i)) (h : ∀ (Z : Scheme.{0}) (r : Z ⟶ (DegPre.BF D F).left) (z : Z) (J), Good D.P.L z J →
      sval σ (r ≫ (DegPre.prB D F).left) z J =
        ∑ i, cst (r ≫ (fst (TF (R := V) F) D.P.A).left) z (b i) * sval (τ i) (r ≫ (DegPre.prB D F).left) z J)
    (j : K → D.P.L.ι) (y : D.P.A.left) (hy : y ∈ LB.wchart D.P.L φ j) :
    cst D.P.A.hom y ϖ ∣ gs (𝟙 _) y (LB.wchart D.P.L φ j) (σ.f j) := by sorry
