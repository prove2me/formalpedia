-- Prove2me | Theorems.hex_f0.hex_00.Thm_GlobalTheory_KS_AdjDlog_exists_units
-- name    : GlobalTheory.KS.AdjDlog.exists_units
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:18:47.442951+00:00
-- url     : https://prove2.me/theorems/f0007ce7-8b80-40d0-82b5-8bf12de8deaf
-- title:
--   Adj Dlog: exists units
-- statement:
--   The Adj Dlog construction uses the exists units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/CohomologyLogDerivativeAdjointEndomorphisms.lean#L116-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/CohomologyLogDerivativeAdjointEndomorphisms.lean#L116-L152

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
variable {X Y Z : Scheme.{0}}

theorem GlobalTheory.KS.AdjDlog.exists_units {L : LB X} (hL : L.IsLB) (ψ ψ' : Sq → (Z ⟶ X)) (i₀ : L.ι)
    (H : LBIso (LB.LinComb L ψ sqε) (LB.LinComb L ψ' sqε))
    (h₀ : ⊤ ≤ ψ ⟨∅⟩ ⁻¹ᵁ L.U i₀) (h₁ : ⊤ ≤ ψ ⟨{1}⟩ ⁻¹ᵁ L.U i₀)
    (h₀' : ⊤ ≤ ψ' ⟨∅⟩ ⁻¹ᵁ L.U i₀) (h₁' : ⊤ ≤ ψ' ⟨{1}⟩ ⁻¹ᵁ L.U i₀)
    (V V' : L.ι → Z.Opens) (h₂ : ∀ i, V i ≤ ψ ⟨{0}⟩ ⁻¹ᵁ L.U i) (h₃ : ∀ i, V i ≤ ψ ⟨{0, 1}⟩ ⁻¹ᵁ L.U i)
    (h₂' : ∀ i, V' i ≤ ψ' ⟨{0}⟩ ⁻¹ᵁ L.U i) (h₃' : ∀ i, V' i ≤ ψ' ⟨{0, 1}⟩ ⁻¹ᵁ L.U i) :
    ∃ W : ∀ i k, Γ(Z, V' i ⊓ V k)ˣ, ∀ i k i' k' (O : Z.Opens), O ≤ V' i ⊓ V k → O ≤ V' i' ⊓ V k' →
      rsT (W i k).val O * pbT (ψ' ⟨{0}⟩) (L.g i i').val O * pbT (ψ ⟨{0, 1}⟩) (L.g k k').val O =
        pbT (ψ' ⟨{0, 1}⟩) (L.g i i').val O * pbT (ψ ⟨{0}⟩) (L.g k k').val O * rsT (W i' k').val O := by sorry
