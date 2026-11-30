-- Prove2me | Theorems.hex_f1.hex_3e.Thm_GlobalTheory_TripleGlue_local_identities
-- name    : GlobalTheory.TripleGlue.local_identities
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:08:20.074732+00:00
-- url     : https://prove2.me/theorems/f13ead03-b177-5815-958a-e4a19666548e
-- title:
--   Triple Glue: local identities
-- statement:
--   The Triple Glue construction uses the local identities property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsTripleGlueTwoOpens.lean#L102-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsTripleGlueTwoOpens.lean#L102-L173

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_9a.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOneOfAppLESectionEqOne
import Definitions.hex_60.hex_77.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SmoothGeometricallyIntegralAbLocusTensorObj
import Definitions.hex_58.hex_03.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenOfRigid
import Definitions.hex_be.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubicalStructureAndSymmetricOfCubeGen
import Definitions.hex_99.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabMapOfLbIso
import Definitions.hex_0c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGlueTwo
import Definitions.hex_b0.hex_22.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MemOfMemImage
import Definitions.hex_d5.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTripleGlueTwoOpens
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
open GlobalTheory GlobalTheory.TripleGlue
open GlobalTheory.CechPic
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.TripleGlue.local_identities {X : Scheme.{0}} {W : X.Opens} {G : Over X} [GrpObj G] [IsCommMonObj G]
    (a : OAct (𝓞 E) G) (c : Pic G.left) (t : SAB H W.toScheme) {ψ : t.G.left ⟶ G.left}
    (gp : IsGrpPullback t.G G W.ι ψ) (ha : ∀ x, (t.act.act x).left ≫ ψ = ψ ≫ (a.act x).left)
    (hc : pull ψ c = cls t.PP.L t.PP.isLB) :
    pull ((G3 G).hom ⁻¹ᵁ W).ι (cub (x3 G) c) = 0 ∧
    pull (G.hom ⁻¹ᵁ W).ι (c - pull (GrpObj.inv (X := G)).left c) = 0 ∧
    (∀ b, pull ((G ⊗ G).hom ⁻¹ᵁ W).ι
      (cub ![fst G G ≫ a.act b, snd G G] c - cub ![fst G G, snd G G ≫ a.act (H.bar b)] c) = 0) ∧
    pull (G.hom ⁻¹ᵁ W).ι (c - cub ![𝟙 G, a.act H.w0] c) = 0 := by sorry
