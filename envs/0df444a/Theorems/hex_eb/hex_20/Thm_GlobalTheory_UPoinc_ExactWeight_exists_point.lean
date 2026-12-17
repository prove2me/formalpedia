-- Prove2me | Theorems.hex_eb.hex_20.Thm_GlobalTheory_UPoinc_ExactWeight_exists_point
-- name    : GlobalTheory.UPoinc.ExactWeight.exists_point
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:01:24.198939+00:00
-- url     : https://prove2.me/theorems/eb208a90-4d8b-5760-95d3-be39140c8c8f
-- title:
--   Exact Weight: exists point
-- statement:
--   The Exact Weight construction uses the exists point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightPartAttainsBoundUniqueShortestVector.lean#L182-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightPartAttainsBoundUniqueShortestVector.lean#L182-L232

import Mathlib
import Definitions.hex_14.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGenLab
import Definitions.hex_ec.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WeightSpaceValuesIntegralTorsionBoundShortestVec
import Definitions.hex_07.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormThetaConstantLePrimitiveGeneratorScale
import Definitions.hex_67.hex_62.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SectionValueAtTorsionPointEqSumTerms
import Definitions.hex_f2.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValueAtFormalTorsion
import Definitions.hex_52.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaConstantValuationsUnitsEveryCoset
import Definitions.hex_54.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UTorsClosed
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_4a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightPartAttainsBoundUniqueShortestVector
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_56.Thm_GlobalTheory_AbelianProjective_exists_point
import Theorems.hex_ce.hex_92.Thm_GlobalTheory_AlgGroup_exists_point
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_ArcPoint_exists_point
import Theorems.hex_ca.hex_b1.Thm_GlobalTheory_BoxSection_exists_point
import Theorems.hex_66.hex_cc.Thm_GlobalTheory_FormalPoint_exists_point
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_5b.hex_12.Thm_GlobalTheory_GradedBezoutCount_exists_point
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_05.hex_28.Thm_GlobalTheory_LocTriv_exists_point
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_1f.hex_86.Thm_GlobalTheory_OpenSubgroupScheme_exists_point
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_d1.hex_07.Thm_GlobalTheory_PullLinear_exists_point
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_c6.hex_90.Thm_GlobalTheory_SS_TorusSlice_exists_point
import Theorems.hex_bc.hex_5f.Thm_GlobalTheory_ShapePull_exists_point
import Theorems.hex_c2.hex_e9.Thm_GlobalTheory_SharpAdjoint_exists_point
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_0e.hex_19.Thm_GlobalTheory_TorsionZero_exists_point
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_TorusCube_HasVal_inv
import Theorems.hex_d0.hex_b5.Thm_GlobalTheory_TorusGrading_exists_point
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_c9.hex_53.Thm_GlobalTheory_UU_UnitCob_exists_point
import Theorems.hex_1d.hex_b5.Thm_GlobalTheory_UU_UnitRigid_exists_point
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_b9.hex_b6.Thm_GlobalTheory_ZH_ConeClosed_exists_point
import Theorems.hex_32.hex_70.Thm_GlobalTheory_ZH_ConePrime_exists_point
import Theorems.hex_83.hex_0c.Thm_GlobalTheory_ZH_LocThetaConv_exists_point
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_42.hex_75.Thm_GlobalTheory_ZH_SecProp_exists_point
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_1d.hex_ce.Thm_GlobalTheory_ZM_PELRep_exists_point
import Theorems.hex_db.hex_c1.Thm_GlobalTheory_ZM_SFam_exists_point
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.UPoinc.USum GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.ExactWeight
open GlobalTheory.ZH.WeightBound GlobalTheory.ZH.GlobalGen GlobalTheory.TorusExt
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {p : ℕ} [Fact p.Prime]
  {y₀ : S.R →+* PadicAlgCl p} {u : ρ.UTest p y₀}
attribute [local instance] gtGroup
set_option maxHeartbeats 1000000

theorem GlobalTheory.UPoinc.ExactWeight.exists_point : ∀ {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {p : ℕ}
    [Fact p.Prime] {y₀ : S.R →+* PadicAlgCl p} (u : ρ.UTest p y₀) (l : u.Lab),
    LL → TwistBCSpanStatement → TWM.VRatioGtStatement → TWStatement → UUStatement → UTorsSt →
    ∀ [CharZero u.V] {ϖ : u.V} (hϖ : Irreducible ϖ) {Q : u.D.toPre.X → ℤ}, QForm.IsQ u.D.toPre ϖ Q →
    ∀ {v : AddValuation (PadicAlgCl p) (WithTop ℚ)} (hv : ValOver ϖ (PadicAlgCl p) v)
      (Φ : u.Geom) {w₀ : W0 u.U.toUnifPre}, NormW u.U.toUnifPre w₀ Φ.rig →
    ∀ {th₀ : SecA u.A (PadicAlgCl p) 1} {ϑ : Fam u.D.toPre (PadicAlgCl p) 1},
      u.U.ExpandsF (PadicAlgCl p) 1 w₀ th₀ ϑ → Prim u.D Q v ϑ →
    ∀ {c : PadicAlgCl p}, c ≠ 0 → (∀ j, Φ.th.f j =
      liftFun u.A.A _ ((Scheme.ΓSpecIso (CommRingCat.of (PadicAlgCl p))).inv.hom c) * th₀.f j) →
    (∀ a : o, ‖y₀ (algebraMap o S.R a)‖ ≤ 1) →
    ∀ (m k : ℕ), S.N = m ^ 2 → 2 ≤ k → k ∣ m → ∀ ν : u.D.toPre.X,
    ∃ h ∈ l.yy.ker, k • m • h = 0 ∧ ∃ ph : QkPt u.D.toPre (PadicAlgCl p) (S.r * S.N), ph.y = 0 ∧
      QkToAkU u.U.toUnifPre (PadicAlgCl p) (S.r * S.N) ph (Φ.pt h) ∧ (∀ (w : GlobalTheory.UT.Frm u.D.toPre (PadicAlgCl p) S.N ph.g.b), w.IsGen → GenV hϖ hv w 0 →
      ∀ (t : SecA u.A (PadicAlgCl p) S.N) (σ : Fam u.D.toPre (PadicAlgCl p) S.N),
        IsComb Φ.s (fun j => y₀ (algebraMap o S.R (S.proj _ (l.wt (m • ν)) j ρ.i₀))) t →
        u.U.ExpandsF (PadicAlgCl p) S.N w₀ t σ → v (coef σ ph.g w (m • ν)) = v c + ((Q ν : ℚ) : WithTop ℚ)) := by sorry
