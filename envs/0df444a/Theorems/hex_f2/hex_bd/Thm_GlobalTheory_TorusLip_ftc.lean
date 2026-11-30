-- Prove2me | Theorems.hex_f2.hex_bd.Thm_GlobalTheory_TorusLip_ftc
-- name    : GlobalTheory.TorusLip.ftc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:04:26.441507+00:00
-- url     : https://prove2.me/theorems/f2bddd30-9742-5087-bea3-14772f7d0632
-- title:
--   Torus Lip: ftc
-- statement:
--   The Torus Lip construction uses the ftc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OneParameterConjugationBound.lean#L240-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OneParameterConjugationBound.lean#L240-L303

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Definitions.hex_fe.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalBasis
import Definitions.hex_19.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryRepMatrixCoefficientBoundStatement
import Definitions.hex_f9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarSubgroupBiInvariantStatement
import Definitions.hex_b7.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalVolumeGrowthStatement
import Definitions.hex_4b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneParameterConjugationBound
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
open GlobalTheory GlobalTheory.TorusLip
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]
variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

theorem GlobalTheory.TorusLip.ftc {ρ : G → (H →L[ℂ] H)} (hρ : IsURep ρ) {δ : G → ℝ} (hδ : Continuous δ) (hinv : ∀ g, δ g⁻¹ = δ g)
    (hsub : ∀ g g', δ (g * g') ≤ δ g + δ g') {c : ℝ} (hc : 0 ≤ c) {ν : Measure G} [SFinite ν]
    (hν : Integrable (fun m => Real.exp (-(c * δ m))) ν) {b : ℝ → G} (hbc : Continuous b) (hb0 : b 0 = 1)
    (hb : ∀ s t, b (s + t) = b s * b t) {v w u : H} (hd : HasDerivAt (fun s => ρ (b s) w) u 0)
    (hw : ∃ C : ℝ, ∀ g, ‖⟪v, ρ g w⟫_ℂ‖ ≤ C * Real.exp (-(c * δ g)))
    (hu : ∃ C : ℝ, ∀ g, ‖⟪v, ρ g u⟫_ℂ‖ ≤ C * Real.exp (-(c * δ g))) (g : G) (s : ℝ) :
    (∫ m, ⟪v, ρ (m * (g * b s)) w⟫_ℂ ∂ν) - ∫ m, ⟪v, ρ (m * g) w⟫_ℂ ∂ν =
      ∫ t in (0:ℝ)..s, ∫ m, ⟪v, ρ (m * (g * b t)) u⟫_ℂ ∂ν := by sorry
