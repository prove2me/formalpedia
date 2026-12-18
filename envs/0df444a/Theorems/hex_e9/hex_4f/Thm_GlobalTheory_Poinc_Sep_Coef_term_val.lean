-- Prove2me | Theorems.hex_e9.hex_4f.Thm_GlobalTheory_Poinc_Sep_Coef_term_val
-- name    : GlobalTheory.Poinc.Sep.Coef.term_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T00:13:49.375098+00:00
-- url     : https://prove2.me/theorems/e94fd419-385d-5b0b-bead-20ae0d5c305d
-- title:
--   Coef: term val
-- statement:
--   The Coef construction uses the term val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTorsionNe.lean#L154-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTorsionNe.lean#L154-L185

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_37.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GsAppTopOfSection
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDominantToUnitLeft
import Definitions.hex_da.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GmSpMapUnitOn
import Definitions.hex_ee.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaNonvanishTorsion
import Definitions.hex_af.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntegralSectionUnitAt
import Definitions.hex_b9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullbackDegPreStrictLineBundleIso
import Definitions.hex_d4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenOfIsoRel
import Definitions.hex_fd.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionNe
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_86.hex_96.Thm_GlobalTheory_ConvFE_term_val
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Sep GlobalTheory.Poinc.Sep.Coef
open GlobalTheory.UT GlobalTheory.UT.SymFrame ReciprocityTheory.ChartRestriction.G.DVR

theorem GlobalTheory.Poinc.Sep.Coef.term_val {V₁ : Type} [CommRing V₁] [IsDomain V₁] (D : DegPre V₁) (F : Type) [Field F]
    [Algebra (FractionRing V₁) F] (th : Fam D F 1)
    (θ : FieldBaseChange.SecOver D.P.A.hom (LB.LinComb D.P.L (D.famφB 0) (DegPre.famε 1))) (lam : F)
    (h : FieldBaseChange.famProj D F 1 0 th = lam • ThetaOne.termF D F 1 0 θ) (χ : D.X) (β : TF (R := V₁) F ⟶ D.P.A)
    (z : (TF (R := V₁) F).left) (J) (hJ : Good D.P.L z J) :
    sval (th.s χ) (lift (𝟙 _) β).left z J = cst F z lam * sval θ (cP D _ χ * β).left z J *
      (@id ((TF (R := V₁) F).left.presheaf.stalk z)ˣ (val (D.psi χ) (jFK (R := V₁) F) z J) *
        (@id ((TF (R := V₁) F).left.presheaf.stalk z)ˣ (val (D.psi 0) (jFK (R := V₁) F) z J))⁻¹).val := by sorry
