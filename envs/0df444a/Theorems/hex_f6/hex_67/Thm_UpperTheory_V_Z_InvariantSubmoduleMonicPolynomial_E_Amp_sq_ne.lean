-- Prove2me | Theorems.hex_f6.hex_67.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_E_Amp_sq_ne
-- name    : UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.E.Amp.sq_ne
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:39:19.251259+00:00
-- url     : https://prove2.me/theorems/f667d752-a005-5dff-92e7-2228b8c26948
-- title:
--   Amp: sq ne
-- statement:
--   The Amp construction uses the sq ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/IwahoriHeckeInjectivity/AmpGrp.lean#L218-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/IwahoriHeckeInjectivity/AmpGrp.lean#L218-L267

import Mathlib
import Definitions.hex_e3.hex_89.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_ClosedProperAlt
import Definitions.hex_71.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_IwahoriHeckeInjectivity_AmpGrp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology UpperTheory.ConvolutionTheory.L1
open scoped ComplexConjugate Pointwise
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.E UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.E.Amp
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {K : Subgroup G} [CompactSpace K]
attribute [local instance] UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.E.Amp._p2m_local_instance_febc6e5456_99
variable (κ : Measure K) [IsProbabilityMeasure κ] (ν : Measure G) [ν.IsHaarMeasure]

theorem UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.E.Amp.sq_ne [κ.IsMulLeftInvariant] [ν.IsInvInvariant] {e : K → ℂ} (he : Continuous e) (hs : ∀ k, e k⁻¹ = conj (e k))
    {ψ : G → ℂ} (hψ : Continuous ψ) (hf : ∀ w, ∫ k : K, e k * ψ (w * k) ∂κ = ψ w) (h1 : ψ 1 ≠ 0) :
    ∃ O ∈ 𝓝 (1 : G), ∀ β : G → ℝ, Continuous β → HasCompactSupport β → (∀ x, 0 ≤ β x) → (∃ x, β x ≠ 0) → (∀ x, β x ≠ 0 → x ∈ O) →
      ∫ g, cv ν (ec κ e fun x => β x) (fun x => conj (ec κ e (fun x => β x) x⁻¹)) g * ψ g ∂ν ≠ 0 := by sorry
