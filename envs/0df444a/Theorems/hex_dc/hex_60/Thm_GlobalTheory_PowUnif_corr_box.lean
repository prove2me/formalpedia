-- Prove2me | Theorems.hex_dc.hex_60.Thm_GlobalTheory_PowUnif_corr_box
-- name    : GlobalTheory.PowUnif.corr_box
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:55:50.004911+00:00
-- url     : https://prove2.me/theorems/dc60a820-d84f-5608-88f4-fea3e4769950
-- title:
--   Pow Unif: corr box
-- statement:
--   The Pow Unif construction uses the corr box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ChangeChart.lean#L223-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ChangeChart.lean#L223-L244

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Definitions.hex_85.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CompatAlongOfSquare
import Definitions.hex_3f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_BoxSymIsSymmetry
import Definitions.hex_35.hex_63.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ChangeChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.PowUnif
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.BoxFamily GlobalTheory.UnifPullRig
variable {B B' G G' T T' T₁ T₁' : Scheme.{0}} {M : LB B} {M' : LB B'} {L : LB G} {j : ℕ}
  {pr : Fin j → (B' ⟶ B)} {prG : Fin j → (G' ⟶ G)} {p : T ⟶ B} {p' : T' ⟶ B'} {f : T ⟶ G} {f' : T' ⟶ G'}

theorem GlobalTheory.PowUnif.corr_box (hM : M.IsLB) (hM' : M'.IsLB) (w : LB.Iso M' (LB.LinComb M pr (fun _ => 1))) {K : Type} [Fintype K]
    {ε : K → ℤ} {φ₀ : Fin j → K → (T ⟶ B)} {φ₁ : Fin j → K → (T₁ ⟶ B)} {φ₀' : K → (T' ⟶ B')} {φ₁' : K → (T₁' ⟶ B')}
    {t₀ : ∀ i, LB.Gen (LB.LinComb M (φ₀ i) ε)} {t₁ : ∀ i, LB.Gen (LB.LinComb M (φ₁ i) ε)}
    {t₀' : LB.Gen (LB.LinComb M' φ₀' ε)} {t₁' : LB.Gen (LB.LinComb M' φ₁' ε)}
    {h₀ : Fin j → (T' ⟶ T)} {h₁ : Fin j → (T₁' ⟶ T₁)} {m : T ⟶ T₁} {m' : T' ⟶ T₁'} (hm : ∀ i, m' ≫ h₁ i = h₀ i ≫ m)
    (c₀ : ∀ i k, φ₀' k ≫ pr i = h₀ i ≫ φ₀ i k) (c₁ : ∀ i k, φ₁' k ≫ pr i = h₁ i ≫ φ₁ i k)
    (c' : ∀ k, m' ≫ φ₁' k = φ₀' k)
    (H₀ : LB.Gen.Maps (LB.linCombIso w φ₀' ε) t₀'
      (GeneratorPullback.boxGen M pr φ₀' ε (fun i => GeneratorPullback.pullAlong M (pr i) (h₀ i) (φ₀ i) ε φ₀' (c₀ i) (t₀ i))))
    (H₁ : LB.Gen.Maps (LB.linCombIso w φ₁' ε) t₁'
      (GeneratorPullback.boxGen M pr φ₁' ε (fun i => GeneratorPullback.pullAlong M (pr i) (h₁ i) (φ₁ i) ε φ₁' (c₁ i) (t₁ i))))
    (H : ∀ i, LB.Gen.Corr M _ _ _ _ (LB.pullGen M _ _ (t₁ i) m) (t₀ i)) :
    LB.Gen.Corr M' _ _ _ _ (LB.pullGen M' _ _ t₁' m') t₀' := by sorry
