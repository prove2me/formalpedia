-- Prove2me | Theorems.hex_e2.hex_bd.Thm_GlobalTheory_UU_PrimeIndex_sval_pow_of_pullG
-- name    : GlobalTheory.UU.PrimeIndex.sval_pow_of_pullG
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:50:24.647656+00:00
-- url     : https://prove2.me/theorems/e2bdc444-50e1-5c64-baee-0723f9b1bfa4
-- title:
--   Prime Index: sval pow of pull G
-- statement:
--   The Prime Index construction uses the sval pow of pull G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ThetaExpansionSupportNotInPrimeIndexSubgroup.lean#L43-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ThetaExpansionSupportNotInPrimeIndexSubgroup.lean#L43-L76

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_bc.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PsiScal
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_2e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniquePullB
import Definitions.hex_5e.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpFOfPull
import Definitions.hex_fc.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PullbackSectionFamilyNeZeroIff
import Definitions.hex_75.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGtPtOfCharacter
import Definitions.hex_e5.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusTorsionToAbelianTorsionThetaActionStatement
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaOperatorPointZeroOfPowerEigenStatement
import Definitions.hex_56.hex_58.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsLinearFourierJacobiExpansionFamily
import Definitions.hex_92.hex_37.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AbelianSectionsIrreducibleThetaGroup
import Definitions.hex_00.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpFOneDimStatement
import Definitions.hex_0c.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LineZeroConst
import Definitions.hex_c6.hex_84.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaPowersExpansionSupportSubgroupStatement
import Definitions.hex_6e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaExpansionSupportNotInPrimeIndexSubgroup
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.PrimeIndex
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]

theorem GlobalTheory.UU.PrimeIndex.sval_pow_of_pullG (U : PreU I D A G) (F : Type) [Field F] [Algebra (FractionRing R) F]
    {T : Over (Spec (CommRingCat.of R))} (φ : TF (R := R) F ⟶ T) (k : ℕ) (θ : U.SecGT T 1) (σ : U.SecGT T k)
    (th : LB.Sec (LPow A.A A.L ((1 : ℕ) : ℤ) (TFK (R := R) F))) (t : LB.Sec (LPow A.A A.L (k : ℤ) (TFK (R := R) F)))
    (h₁ : U.PullG F φ 1 θ th) (hk : U.PullG F φ k σ t)
    (hp : ∀ (Z : Scheme.{0}) (r : Z ⟶ (T ⊗ G).left) (z : Z) (J), Good U.P.L.L z J → sval σ r z J = sval θ r z J ^ k)
    (z : (TFK (R := R) F ⊗ A.A).left) (JA) (hA : Good A.L z JA) :
    sval (L := A.L) (φ := fun _ : Fin 1 => (snd (TFK (R := R) F) A.A).left) (ε := fun _ => (k : ℤ)) t (𝟙 _) z JA =
      sval (L := A.L) (φ := fun _ : Fin 1 => (snd (TFK (R := R) F) A.A).left) (ε := fun _ => ((1 : ℕ) : ℤ)) th
        (𝟙 _) z JA ^ k := by sorry
