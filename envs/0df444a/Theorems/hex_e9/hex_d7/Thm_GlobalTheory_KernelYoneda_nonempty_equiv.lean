-- Prove2me | Theorems.hex_e9.hex_d7.Thm_GlobalTheory_KernelYoneda_nonempty_equiv
-- name    : GlobalTheory.KernelYoneda.nonempty_equiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T08:59:47.235071+00:00
-- url     : https://prove2.me/theorems/e9d73e5b-7cef-547a-ac1b-4422b41b558d
-- title:
--   Kernel Yoneda: nonempty equiv
-- statement:
--   The Kernel Yoneda construction uses the nonempty equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsPerfectFreeFiniteComplex.lean#L131-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsPerfectFreeFiniteComplex.lean#L131-L150

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_9b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CoordOfHasWeight
import Definitions.hex_73.hex_81.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsKernelVector
import Definitions.hex_31.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_TrivBasicOpenOfTrivFibre
import Definitions.hex_d8.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_VeryAmpleCompactQuasiSeparatedAffineCharts
import Definitions.hex_f8.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ThreeTermComplexOfProjectiveCechModel
import Definitions.hex_0a.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechLBHomologyFiniteOfAffineCover
import Definitions.hex_59.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProjByBaseChange
import Definitions.hex_c5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UnifPreGenericFibreSurjectiveAppTopAndIsIntegral
import Definitions.hex_4d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CechLBExactAtOfDimLt
import Definitions.hex_fa.hex_96.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CechComplexAcyclicPrimitiveNontrivialAlgClosedStatement
import Definitions.hex_74.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPerfectFreeFiniteComplex
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KernelYoneda
open Matrix
variable {A : Type} [CommRing A]
open TrivSqZeroExt

theorem GlobalTheory.KernelYoneda.nonempty_equiv {a b a' b' : ℕ} (D : Matrix (Fin b) (Fin a) A) (D' : Matrix (Fin b') (Fin a') A)
    (Rel : ∀ (R : Type) [CommRing R] (_ : A →+* R), (Fin a → R) → (Fin a' → R) → Prop)
    (zero : Rel A (RingHom.id A) 0 0)
    (nat : ∀ (R S : Type) [CommRing R] [CommRing S] (g : A →+* R) (h : R →+* S) v w,
      Rel R g v w → Rel S (h.comp g) (h ∘ v) (h ∘ w))
    (ex : ∀ (R : Type) [CommRing R] (g : A →+* R) v, (D.map g).mulVec v = 0 →
      ∃ w, (D'.map g).mulVec w = 0 ∧ Rel R g v w)
    (un : ∀ (R : Type) [CommRing R] (g : A →+* R) v w w', (D'.map g).mulVec w = 0 →
      (D'.map g).mulVec w' = 0 → Rel R g v w → Rel R g v w' → w = w')
    (ex' : ∀ (R : Type) [CommRing R] (g : A →+* R) w, (D'.map g).mulVec w = 0 →
      ∃ v, (D.map g).mulVec v = 0 ∧ Rel R g v w)
    (un' : ∀ (R : Type) [CommRing R] (g : A →+* R) v v' w, (D.map g).mulVec v = 0 →
      (D.map g).mulVec v' = 0 → Rel R g v w → Rel R g v' w → v = v') :
    Nonempty (Coker D' ≃ₗ[A] Coker D) := by sorry
