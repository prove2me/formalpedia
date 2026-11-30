-- Prove2me | Theorems.hex_f7.hex_83.Thm_GlobalTheory_KS_AdjDlog_exists_prim
-- name    : GlobalTheory.KS.AdjDlog.exists_prim
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:18:43.313797+00:00
-- url     : https://prove2.me/theorems/f7831aca-dba2-4470-b6ef-bf4e26a23bd5
-- title:
--   Adj Dlog: exists prim
-- statement:
--   The Adj Dlog construction uses the exists prim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/CohomologyLogDerivativeAdjointEndomorphisms.lean#L264-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/CohomologyLogDerivativeAdjointEndomorphisms.lean#L264-L297

import Mathlib
import Definitions.hex_53.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsInvDer
import Definitions.hex_0c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LeISupInfPreimage
import Definitions.hex_6b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_InvariantVectorFieldsAlongGroupHom
import Definitions.hex_58.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ConstThickeningFieldStructure
import Definitions.hex_a9.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueInvariantVectorFieldOfTangent
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_0d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CohomologyLogDerivativeAdjointEndomorphisms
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
open scoped CategoryTheory.Obj TensorProduct ContDiff
open GlobalTheory.KS
noncomputable section
open GlobalTheory GlobalTheory.KS GlobalTheory.KS.AdjDlog
variable {K : Type} [Field K] (A : Over (Sp K))

theorem GlobalTheory.KS.AdjDlog.exists_prim {I : Type} (U U' : I → A.left.Opens)
    (W : ∀ i k, Γ((epsR K ⊗ A).left, (snd (epsR K) A).left ⁻¹ᵁ U i ⊓ (snd (epsR K) A).left ⁻¹ᵁ U' k)ˣ) :
    ∃ β : ∀ i k, Γ(A.left, U i ⊓ U' k), ∀ i k i' k' (O : A.left.Opens), O ≤ U i ⊓ U' k → O ≤ U i' ⊓ U' k' →
      ∀ G c H φ : Γ(A.left, O), IsUnit G → IsUnit H →
      rsT (W i k).val ((snd (epsR K) A).left ⁻¹ᵁ O) * ((snd (epsR K) A).left.app O).hom G *
          (((snd (epsR K) A).left.app O).hom H + eF A _ * ((snd (epsR K) A).left.app O).hom (H * φ)) =
        (((snd (epsR K) A).left.app O).hom G + eF A _ * ((snd (epsR K) A).left.app O).hom (G * c)) *
          ((snd (epsR K) A).left.app O).hom H * rsT (W i' k').val ((snd (epsR K) A).left ⁻¹ᵁ O) →
      rsT (β i k) O + φ = c + rsT (β i' k') O := by sorry
