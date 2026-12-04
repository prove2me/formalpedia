-- Prove2me | Theorems.hex_f3.hex_e5.Thm_GlobalTheory_Vanishing_H0_val_pull
-- name    : GlobalTheory.Vanishing.H0.val_pull
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:57:10.779424+00:00
-- url     : https://prove2.me/theorems/f3e51640-4df0-5f41-b9ca-dd10d7f1ac96
-- title:
--   H0: val pull
-- statement:
--   The H0 construction uses the val pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/CommGroupMulMulEqMulInvMulMulMul.lean#L262-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/CommGroupMulMulEqMulInvMulMulMul.lean#L262-L270

import Mathlib
import Definitions.hex_59.hex_9f.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_DivSheaf
import Definitions.hex_40.hex_44.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsQuasiRegularSeqSelfIffLocalizationMaximal
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
import Definitions.hex_0e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSubPtsCutBaseChangeIff
import Definitions.hex_27.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CommGroupMulMulEqMulInvMulMulMul
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull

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
open GlobalTheory GlobalTheory.Vanishing
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.LB GlobalTheory.CechPic GlobalTheory.TangentOrigin
open GlobalTheory.TopForm (le_preimage_inf)
variable {k k' : Type} [CommRing k] [CommRing k'] {Y T : Scheme.{0}}
open GlobalTheory.Vanishing.H0
variable {p : Y ⟶ Sp k} {B : LB Y} {O O' : Y.Opens}
variable {R : Type} [CommRing R]

theorem GlobalTheory.Vanishing.H0.val_pull (r : T ⟶ Y) {W : T.Opens} (h : W ≤ r ⁻¹ᵁ O) (x : Sp R ⟶ T) (j : (B.pull r).ι)
    (hW : ⊤ ≤ x ⁻¹ᵁ W) (hj : ⊤ ≤ x ⁻¹ᵁ (B.pull r).U j) (hO : ⊤ ≤ (x ≫ r) ⁻¹ᵁ O)
    (hi : ⊤ ≤ (x ≫ r) ⁻¹ᵁ B.U (j PUnit.unit)) (f : H0 p B O) :
    val x j hW hj (pull r h f) = val (x ≫ r) (j PUnit.unit) hO hi f := by sorry
