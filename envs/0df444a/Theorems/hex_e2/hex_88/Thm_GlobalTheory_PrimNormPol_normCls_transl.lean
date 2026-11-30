-- Prove2me | Theorems.hex_e2.hex_88.Thm_GlobalTheory_PrimNormPol_normCls_transl
-- name    : GlobalTheory.PrimNormPol.normCls_transl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:36:45.594672+00:00
-- url     : https://prove2.me/theorems/e288ad64-37ae-5bcb-922e-1e10abd51b99
-- title:
--   Prim Norm Pol: norm Cls transl
-- statement:
--   The Prim Norm Pol construction uses the norm Cls transl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/NormalisedPolarisation.lean#L92-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/NormalisedPolarisation.lean#L92-L116

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfMemChart
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_ee.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NormalisedPolarisation
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.PrimNormPol
open GlobalTheory.MulPull GlobalTheory.PrimNorm
variable {S : Scheme.{0}} {B : Over S} [GrpObj B] [IsCommMonObj B] {L : LB B.left}

theorem GlobalTheory.PrimNormPol.normCls_transl (hL : L.IsLB) (w : B ⟶ B) {T : Over S} (x : T ⟶ B) (V : T.left.Opens)
    (c : ∃ c : LB.Gen ((Out.translDiff B (cubeLB B ![𝟙 B, w] L) x).pull ((fst T B).left ⁻¹ᵁ V).ι), c.IsGen)
    {Z : Over S} (u : Z ⟶ T) (b : Z ⟶ B) (hu : ∀ z, u.left z ∈ V) :
    normCls L w ((u ≫ x) * b).left = normCls L w b.left := by sorry
