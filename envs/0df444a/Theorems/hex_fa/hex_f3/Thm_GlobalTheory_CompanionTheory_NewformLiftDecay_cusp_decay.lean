-- Prove2me | Theorems.hex_fa.hex_f3.Thm_GlobalTheory_CompanionTheory_NewformLiftDecay_cusp_decay
-- name    : GlobalTheory.CompanionTheory.NewformLiftDecay.cusp_decay
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:12:34.79199+00:00
-- url     : https://prove2.me/theorems/faf34893-501e-50ab-87dd-8488d00a56c0
-- title:
--   Newform Lift Decay: cusp decay
-- statement:
--   The Newform Lift Decay construction uses the cusp decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftRapidDecay.lean#L191-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftRapidDecay.lean#L191-L215

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_55.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftRapidDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Automorphic.AdelicGLn (integralFiniteGL FiniteAdelicGL prodEquiv)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate MatrixGroups ModularForm
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewformLiftDecay
open ConjAct Pointwise

theorem GlobalTheory.CompanionTheory.NewformLiftDecay.cusp_decay (k : ℤ) (N : ℕ) [NeZero N] (f : CuspForm (CongruenceSubgroup.Gamma1 N) k) (γ : GL (Fin 2) ℚ)
    (hγ : 0 < (γ.det.val : ℚ)) (M : ℕ) :
    ∃ C : ℝ, ∀ z : UpperHalfPlane, 1 ≤ z.im →
      ‖archLift k (f : UpperHalfPlane → ℂ) (toReal γ * borelGL z)‖ ≤ C * (z.im⁻¹) ^ M := by sorry
