-- Prove2me | Theorems.hex_eb.hex_9c.Thm_GlobalTheory_ZJ_TestNorm_wv_trans
-- name    : GlobalTheory.ZJ.TestNorm.wv_trans
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:53:43.701049+00:00
-- url     : https://prove2.me/theorems/eb9c820f-ecf1-457f-aac2-d4f49aecd0c3
-- title:
--   Test Norm: wv trans
-- statement:
--   The Test Norm construction uses the wv trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsIsRigNorm.lean#L51-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsIsRigNorm.lean#L51-L61

import Mathlib
import Definitions.hex_ac.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_CubicalExtendsSt
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_72.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsInverseExtensionProperClosure
import Definitions.hex_2f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyThetaExtensionTest
import Definitions.hex_69.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UnEqOfFineCharts
import Definitions.hex_c6.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsRigNorm
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.TestNorm
open CubeGen
variable {p : ℕ} [Fact p.Prime]
variable {H HK A : Scheme.{0}} {M : LB H} {L : LB A} {j : HK ⟶ H} {φ : HK ⟶ A}

theorem GlobalTheory.ZJ.TestNorm.wv_trans {w : LB.Iso (L.pull φ) (M.pull j)} (hw : w.IsGen) {c : Sp (OO p) ⟶ H}
    {q : Sp (PadicAlgCl p) ⟶ HK} (h : q ≫ j = gPt p ≫ c) {a a' : M.ι} {b b' : L.ι} (ha : c (cPt p) ∈ M.U a)
    (ha' : c (cPt p) ∈ M.U a') (hb : (q ≫ φ) (z₀ p) ∈ L.U b) (hb' : (q ≫ φ) (z₀ p) ∈ L.U b') :
    un p (gm (q ≫ φ) (z₀ p) _ (L.g b b')) * wv w q a b = wv w q a' b' := by sorry
