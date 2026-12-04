-- Prove2me | Theorems.hex_e5.hex_9c.Thm_GlobalTheory_UnboxQk_prod_th_factor
-- name    : GlobalTheory.UnboxQk.prod_th_factor
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:47:51.018267+00:00
-- url     : https://prove2.me/theorems/e59cbf9d-7031-5a47-92c0-2aa8879597a2
-- title:
--   Unbox Qk: prod th factor
-- statement:
--   The Unbox Qk construction uses the prod th factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsIsBoxQkToA.lean#L89-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsIsBoxQkToA.lean#L89-L94

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_dc.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCSt
import Definitions.hex_73.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxMaps
import Definitions.hex_a7.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsPhiRelSmul
import Definitions.hex_a7.hex_41.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpBijFOfAdmissibleBase
import Definitions.hex_b9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PtEqOfProportional
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_f5.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIsBoxQkToA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.UnboxQk
open GlobalTheory.BoxFamily GlobalTheory.BoxQk GlobalTheory.TorusExt
variable {R : Type} [CommRing R] [IsDomain R] {j : ℕ} {D' D : DegPre R} (pD : IsPowDeg D' D j)
  {F : Type} [Field F] [Algebra (FractionRing R) F]
variable {y : (TF (R := R) F).left} {J : ((TF (R := R) F).left ⟶ D.P.A.left) → D.P.L.ι}
  {J' : ((TF (R := R) F).left ⟶ D'.P.A.left) → D'.P.L.ι} (hJ : Good D.P.L y J) (hJ' : Good D'.P.L y J')
include hJ

theorem GlobalTheory.UnboxQk.prod_th_factor (i : Fin j) (χ : D.X) (x w : TF (R := R) F ⟶ D'.P.A) :
    ∏ i', th D y J (cP D' _ (intersection_update_fsHerm_neg_one pD i χ) ≫ pD.pw.pr i') (x ≫ pD.pw.pr i') (w ≫ pD.pw.pr i') =
      th D y J (cP D _ χ) (x ≫ pD.pw.pr i) (w ≫ pD.pw.pr i) := by sorry
