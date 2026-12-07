-- Prove2me | Theorems.hex_f4.hex_99.Thm_P2M_GlobalTheory_CompanionTheory_LiftCusp_slash_periodic__0420455610eb
-- name    : P2M_GlobalTheory_CompanionTheory_LiftCusp_slash_periodic__0420455610eb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:13.421468+00:00
-- url     : https://prove2.me/theorems/f499b980-cb24-540d-963b-13bde5a0cf04
-- title:
--   P2 M Global Theory Companion Theory Lift Cusp slash periodic  0420455610eb: P2 M Global Theory Companion Theory Lift Cusp slash periodic  0420455610eb
-- statement:
--   The P2 M Global Theory Companion Theory Lift Cusp slash periodic  0420455610eb construction uses the P2 M Global Theory Companion Theory Lift Cusp slash periodic  0420455610eb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftCuspForm.lean#L31-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftCuspForm.lean#L31-L43

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_51.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftCuspForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Set Filter Topology CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped NumberField.AdeleRing MatrixGroups ModularForm Manifold ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LiftCusp
open GroundTheory.Automorphic GroundTheory.Automorphic.GL2Classical GroundTheory.Automorphic.AutomorphicForm
open AdelicGLn GroundTheory.Global ModularForm
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable {N : ℕ} [NeZero N] {k : ℤ}

theorem P2M_GlobalTheory_CompanionTheory_LiftCusp_slash_periodic__0420455610eb {f : ℍ → ℂ}
    (hf : ∀ γ ∈ (Gamma1 N : Subgroup (GL (Fin 2) ℝ)), f ∣[k] γ = f) {δ : GL (Fin 2) ℝ} (T : ℝ)
    {s : SL(2, ℤ)} (hs : s ∈ Gamma1 N)
    (hreal : Matrix.SpecialLinearGroup.mapGL ℝ s * δ = δ * unipReal T) (z : ℍ) :
    (f ∣[k] δ) (T +ᵥ z) = (f ∣[k] δ) z := by sorry

alias «GlobalTheory».«CompanionTheory».«LiftCusp».«slash_periodic₁» := P2M_GlobalTheory_CompanionTheory_LiftCusp_slash_periodic__0420455610eb
