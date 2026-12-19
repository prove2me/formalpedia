-- Prove2me | Theorems.hex_e2.hex_20.Thm_UpperTheory_integralOperator_fixed_invariant_of_left_invariant_kernel
-- name    : UpperTheory.integralOperator_fixed_invariant_of_left_invariant_kernel
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T02:17:14.503837+00:00
-- url     : https://prove2.me/theorems/e22037ef-34a7-5738-8f84-9fc8d336c86e
-- title:
--   Upper Theory: integral Operator fixed invariant of left invariant kernel
-- statement:
--   The Upper Theory construction uses the integral Operator fixed invariant of left invariant kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/IntegralOperatorFixedInvariantOfLeftInvariantKer.lean#L7-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/IntegralOperatorFixedInvariantOfLeftInvariantKer.lean#L7-L47

import Definitions.hex_b6.hex_5a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_LocUApply
import Definitions.hex_95.hex_ff.Def_Development_AutomorphicArithmetic_TwistedTraces_IntegralOperatorFixedInvariantOfLeftInvariantKer
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_10.hex_a4.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_adjoint
import Theorems.hex_0f.hex_26.Thm_GroundTheory_Automorphic_IsTraceClass_adjoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Filter GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.CuspidalSpectrum GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets GlobalTheory.PRep Formalism.BasicNotions GlobalTheory.CuspRep GlobalTheory.SmGL UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.C.Sf
open scoped InnerProductSpace

theorem UpperTheory.integralOperator_fixed_invariant_of_left_invariant_kernel :
    ∀ (G H S : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [AddCommGroup S] [Module ℂ S] (π : UnitaryRep G H) (τ : Representation ℂ G S) (m : Measure G) [m.IsMulLeftInvariant] (φ : G → ℂ) (T : H →L[ℂ] H) (A : S →ₗ[ℂ] S) (U : Subgroup G), IsOp π m φ T → IsIntegralOp m τ φ A → (∀ u ∈ U, ∀ g, φ (u * g) = φ g) → (∀ v, T v ∈ fixU π U) ∧ (∀ x, A x ∈ fixedVectors τ U) ∧ (∀ D : Submodule ℂ H, IsClosed (D : Set H) → π.IsInvariant D → ∀ v ∈ D, T v ∈ D) ∧ (∀ B : H →L[ℂ] H, (∀ g v, π g (B v) = B (π g v)) → (∀ g v, π g (ContinuousLinearMap.adjoint B v) = ContinuousLinearMap.adjoint B (π g v)) → ∀ v, T (B v) = B (T v)) ∧ ∀ f : S →ₗ[ℂ] H, Eqv τ π ⊤ f → ∀ x, T (f x) = f (A x) := by sorry
