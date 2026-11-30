-- Prove2me | Theorems.hex_e3.hex_73.Thm_GlobalTheory_ConstTermZero_form_zero
-- name    : GlobalTheory.ConstTermZero.form_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:35:15.942127+00:00
-- url     : https://prove2.me/theorems/e3733166-d072-5341-baec-2a6f77162a02
-- title:
--   Const Term Zero: form zero
-- statement:
--   The Const Term Zero construction uses the form zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryRepFormalDegreeBound.lean#L264-L374
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryRepFormalDegreeBound.lean#L264-L374

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Definitions.hex_5c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMeasurableCutoffFibreIntegralOneSubgroupStatement
import Definitions.hex_1c.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedVectorDifferentiableStatement
import Definitions.hex_8e.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneParameterConjugationBoundStatement
import Definitions.hex_96.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TorusModulusUnipotentRadicalUnitaryGroupStatement
import Definitions.hex_19.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryRepMatrixCoefficientBoundStatement
import Definitions.hex_19.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoeffEqZeroOfLipschitzUnitaryFlowDecayStatement
import Definitions.hex_cc.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicSplitTorusIwasawaUnitaryGroupStatement
import Definitions.hex_f9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarSubgroupBiInvariantStatement
import Definitions.hex_b7.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalVolumeGrowthStatement
import Definitions.hex_1e.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DecayOfMemSpan
import Definitions.hex_4a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanDecay
import Definitions.hex_69.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryRepFormalDegreeBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.ConstTermZero
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem GlobalTheory.ConstTermZero.form_zero {ρ : G → (H →L[ℂ] H)} (hρ : IsURep ρ) {D : G → ℝ} {c τ r κ C₀ : ℝ} (hτ : 0 ≤ τ) (hc : 3 * τ < c)
    (hr : 0 < r) (hκ : |κ| ≤ 2 * τ) {μ ν : Measure G} {N : Set G} (hN : ν Nᶜ = 0)
    (hD : ∀ g g', D (g * g') ≤ D g + D g') (hDi : ∀ g, D g⁻¹ = D g)
    (hi : ∀ b, τ < b → Integrable (fun m => Real.exp (-(b * D m))) ν) {a : ℝ → G}
    (ha0 : a 0 = 1) (hadd : ∀ s t, a (s + t) = a s * a t) (ha : ∀ s, D (a s) ≤ |s|)
    (ha' : ∀ s, ∀ m ∈ N, |s| ≤ D (m * a s))
    (hmod : ∀ s, ν.map (fun m => a s * m * (a s)⁻¹) = ENNReal.ofReal (Real.exp (κ * s)) • ν)
    (V : Submodule ℂ H) (hV : ∀ g, ∀ v ∈ V, ρ g v ∈ V) (hdec : ∀ v ∈ V, ∀ u ∈ V, Decays ρ D c v u)
    {w : H} (hw : w ∈ V) (β : G → ENNReal)
    (hnorm : ∀ v ∈ V, ∫ g, ((β g).toReal : ℂ) * ((∫ m, ⟪v, ρ (m * g) w⟫_ℂ ∂ν) *
      star (∫ m, ⟪v, ρ (m * g) w⟫_ℂ ∂ν)) ∂μ = (∫ m, ⟪v, ρ m v⟫_ℂ ∂ν) * (r : ℂ))
    (hlip : ∀ v ∈ V, ∀ s : ℝ, |s| ≤ 1 → ∫ g, (β g).toReal * ‖(∫ m, ⟪v, ρ (m * (a s * g)) w⟫_ℂ ∂ν) -
      (∫ m, ⟪v, ρ (m * g) w⟫_ℂ ∂ν)‖ ^ 2 ∂μ ≤ C₀ * s ^ 2 * (∫ m, ⟪v, ρ m v⟫_ℂ ∂ν).re) :
    ∀ v ∈ V, ∫ m, ⟪v, ρ m v⟫_ℂ ∂ν = 0 := by sorry
