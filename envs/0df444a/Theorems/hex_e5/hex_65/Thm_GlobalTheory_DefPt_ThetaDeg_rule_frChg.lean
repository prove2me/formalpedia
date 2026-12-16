-- Prove2me | Theorems.hex_e5.hex_65.Thm_GlobalTheory_DefPt_ThetaDeg_rule_frChg
-- name    : GlobalTheory.DefPt.ThetaDeg.rule_frChg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:14:16.458486+00:00
-- url     : https://prove2.me/theorems/e5657a5d-d795-5c6d-8f90-3b0070cc5ab4
-- title:
--   Theta Deg: rule fr Chg
-- statement:
--   The Theta Deg construction uses the rule fr Chg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLineDegreeGeHalfDetLieDefinitePoint.lean#L26-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLineDegreeGeHalfDetLieDefinitePoint.lean#L26-L70

import Mathlib
import Definitions.hex_f4.hex_31.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EigLatLe
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_da.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FiniteNotLocFrOne
import Definitions.hex_57.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeySectionValuationBoundsDifferent
import Definitions.hex_3a.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyFamOne
import Definitions.hex_96.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaKeyRuleTriangularFrameChangeFourthPower
import Definitions.hex_57.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniversalTripleFibresBaseChangeKeyData
import Definitions.hex_cd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsHomFamilyOfPureTypeComplexTriple
import Definitions.hex_dd.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_NormMulDetGram
import Definitions.hex_cd.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLineDegreeGeHalfDetLieDefinitePoint
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefPt GlobalTheory.DefPt.ThetaDeg
open AlgebraicGeometry CategoryTheory Limits NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LamT GlobalTheory.KeyFourth GlobalTheory.Frames GlobalTheory.CM
open GlobalTheory.IndefiniteRowSideFullHecke.FibreFramesOnModels
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.DefPt.ThetaDeg.rule_frChg {κ : KeyRule} (hκ : IsKeyRule κ) {g : ℕ} (e : Fin g ≃ Σ τ : E →+* ℂ, Fin (Dw.mult τ))
    {K : Type} [Field K] [CharZero K] [Algebra c.F K] (M : Mats Dw K) (a : K) (y y' : FrPt Xo c K)
    (Φ : FibKey Xo K y.x) (Φ' : FibKey Xo K y'.x) (hb : FrChg M a y y') (hT : Tied e y.s y.u Φ)
    (hT' : Tied e y'.s y'.u Φ') :
    a ^ 8 * (κ K Φ'.key : K) = (∏ τ, (M τ).det) ^ 4 * (κ K Φ.key : K) := by sorry
