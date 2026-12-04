-- Prove2me | Theorems.hex_fe.hex_2a.Thm_GlobalTheory_TUniq_emb_fibre
-- name    : GlobalTheory.TUniq.emb_fibre
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:35:13.189261+00:00
-- url     : https://prove2.me/theorems/fe2a63e9-f265-59e8-89e9-e149d8e04003
-- title:
--   TUniq: emb fibre
-- statement:
--   The TUniq construction uses the emb fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ThetaLevelIsoUniqueOfDenseCommonFibres.lean#L44-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ThetaLevelIsoUniqueOfDenseCommonFibres.lean#L44-L65

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_bb.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordOfRatio
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordBcScaleUnique
import Definitions.hex_61.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ProjectiveRepresentationPullbackCoordinates
import Definitions.hex_7e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaEmbeddingSectionsBaseChangeAffine
import Definitions.hex_e7.hex_21.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MemIdealOfOfDense
import Definitions.hex_ea.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SpMapCompRingHomComp
import Definitions.hex_61.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSchemeMapOfProjectiveCoordinates
import Definitions.hex_49.hex_91.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLocalMultiplicationPullbackThetaEmbedding
import Definitions.hex_ee.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaConstantsLocallyOnBase
import Definitions.hex_29.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAlgClosedJoinOfMemRange
import Definitions.hex_fb.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LbIsoOfCompat
import Definitions.hex_f0.hex_82.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FixGeometricTorsion
import Definitions.hex_2c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelIsoUniqueOfDenseCommonFibres
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.TUniq
open ReciprocityTheory.ChartRestriction.G.Out
variable {o : Type} [CommRing o] {g N' : ℕ} {J : Type} {b : TBase o (N' ^ 2)} {S : Scheme.{0}} {s : S ⟶ Sp o}

theorem GlobalTheory.TUniq.emb_fibre (h₂ : Laws2) {t : TObj g (N' ^ 2) J b s} {m : ℕ} (hm : m ∣ N') {T : Over S} (hT : IsAffine T.left)
    {σ} (H : t.Emb m T σ) {K : Type} [Field K] {su : Sp K ⟶ Sp o} {u : TObj g (N' ^ 2) J b su} {x : Sp K ⟶ S}
    {ψ : u.A.left ⟶ t.A.left} (h : MapBy u t x ψ) (x₀ : Sp K ⟶ T.left) (hx : x₀ ≫ T.hom = x) :
    ∃ σ₁, u.Emb m (baseOver _) σ₁ ∧ ∀ (B : Type) [Field B] (y₁ : Sp B ⟶ (baseOver _ ⊗ u.A).left)
      (y : Sp B ⟶ (T ⊗ t.A).left), y ≫ (fst T t.A).left = y₁ ≫ (fst _ u.A).left ≫ x₀ →
        y ≫ (snd T t.A).left = y₁ ≫ (snd _ u.A).left ≫ ψ → ∀ w, SecCoord _ σ₁ y₁ w ↔ SecCoord _ σ y w := by sorry
