-- Prove2me | Theorems.hex_dc.hex_cb.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_KX_absI
-- name    : UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX.absI
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:29:57.718054+00:00
-- url     : https://prove2.me/theorems/dccbe3fd-da00-4ceb-9523-d0a11194462e
-- title:
--   KX: abs I
-- statement:
--   The KX construction uses the abs I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/SpectralOperatorNorms/HeightTwoBlocks/AbsMain.lean#L33-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/SpectralOperatorNorms/HeightTwoBlocks/AbsMain.lean#L33-L51

import Definitions.hex_1c.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_HeightTwoBlocks_ZeroLine
import Definitions.hex_6d.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_HeightTwoBlocks_AbsMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX

theorem UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX.absI {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] (ν : Measure M) [IsFiniteMeasure ν]
    (l : M → G) (hl : Continuous l) (F : M → ℂ) (hF : Continuous F) (W : G → ℂ) (hW : Continuous W)
    (hb : ∀ C : Set G, IsCompact C → ∃ B : ℝ, ∀ m, ∀ g ∈ C, ‖F m‖ * ‖W (l m * g)‖ ≤ B)
    (ρ : Measure G) [IsFiniteMeasure ρ] (U : Set G) (hU : IsCompact U) (hρ : ∀ᵐ k ∂ρ, k ∈ U) (e : G → ℂ) (he : Continuous e)
    (hf : ∀ g, ∫ k, e k * W (g * k) ∂ρ = W g) :
    (∀ g, Integrable (fun m => conj (F m) * W (l m * g)) ν) ∧ Continuous (fun g => ∫ m, conj (F m) * W (l m * g) ∂ν) ∧
      ∀ g, ∫ k, e k * ∫ m, conj (F m) * W (l m * (g * k)) ∂ν ∂ρ = ∫ m, conj (F m) * W (l m * g) ∂ν := by sorry
