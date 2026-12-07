-- Prove2me | Theorems.hex_e4.hex_65.Thm_P2M_GlobalTheory_CompanionTheory_LiftCusp_exists_period__37adea6e288f
-- name    : P2M_GlobalTheory_CompanionTheory_LiftCusp_exists_period__37adea6e288f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:15:58.065091+00:00
-- url     : https://prove2.me/theorems/e465b8d3-f5f3-5eba-bf7f-396a7636160a
-- title:
--   P2 M Global Theory Companion Theory Lift Cusp exists period  37adea6e288f: P2 M Global Theory Companion Theory Lift Cusp exists period  37adea6e288f
-- statement:
--   The P2 M Global Theory Companion Theory Lift Cusp exists period  37adea6e288f construction uses the P2 M Global Theory Companion Theory Lift Cusp exists period  37adea6e288f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftCuspForm.lean#L77-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftCuspForm.lean#L77-L140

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

theorem P2M_GlobalTheory_CompanionTheory_LiftCusp_exists_period__37adea6e288f (δ : GL (Fin 2) ℚ) : ∃ D : ℕ, 0 < D ∧ ∀ M : ℕ, D ∣ M → ∃ s ∈ Gamma1 N,
    Matrix.SpecialLinearGroup.mapGL ℝ s * toReal δ = toReal δ * unipReal (M : ℝ) := by sorry

alias «GlobalTheory».«CompanionTheory».«LiftCusp».«exists_period₁» := P2M_GlobalTheory_CompanionTheory_LiftCusp_exists_period__37adea6e288f
