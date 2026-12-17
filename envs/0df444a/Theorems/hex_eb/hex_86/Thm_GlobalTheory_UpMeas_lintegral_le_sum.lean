-- Prove2me | Theorems.hex_eb.hex_86.Thm_GlobalTheory_UpMeas_lintegral_le_sum
-- name    : GlobalTheory.UpMeas.lintegral_le_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:13:21.111542+00:00
-- url     : https://prove2.me/theorems/eb862ed1-8454-555d-a5e6-1d14990ade46
-- title:
--   Up Meas: lintegral le sum
-- statement:
--   The Up Meas construction uses the lintegral le sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryIntegralOffStrata.lean#L111-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryIntegralOffStrata.lean#L111-L159

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_7a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableSetInterPreimage
import Definitions.hex_3e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedSubsetPartitionNull
import Definitions.hex_ef.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedImmersionChartInjectiveDerivative
import Definitions.hex_5c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoordsBaseChange
import Definitions.hex_10.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSourceIffOfDensity
import Definitions.hex_67.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryIntegralOffStrata
import Theorems.hex_9f.hex_05.Thm_GlobalTheory_DivisibleUnits_target
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_cd.hex_43.Thm_GlobalTheory_NatMulMemUnitaryExistence_target
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UpMeas
open Set Filter Topology MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.TruncCoord GlobalTheory.RegToResolution
open scoped ENNReal
variable {d n : ℕ} {X M : Type} [TopologicalSpace X] [TopologicalSpace M]

theorem GlobalTheory.UpMeas.lintegral_le_sum [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] (A : FinHolAtlas d X) {m : ℕ}
    (Zs S : Fin m → Set X) (P : LocPot X) (f : X → ℝ≥0∞) (μ : Measure M) {u : M → X} (hu : Function.Injective u)
    {G : Set M} (hG : μ Gᶜ = 0)
    (h : ∀ y ∈ G, ∃ N : Set M, IsOpen N ∧ y ∈ N ∧ ∃ (a : Fin m) (ψ : OpenPartialHomeomorph X (Fin d → ℂ))
      (e : M → Fin n → ℂ), IsStraightening A (Zs a) n ψ ∧
      (∀ x ∈ N, padZero n d (e x) ∈ ψ.target ∧ param n ψ (e x) = u x ∧ u x ∈ S a) ∧
      ∀ B, MeasurableSet B → B ⊆ N → MeasurableSet (e '' B) ∧
        ∫⁻ x in B, f (u x) ∂μ ≤ ∫⁻ z in e '' B, f (param n ψ z) * ‖paramDens n P ψ z‖ₑ) :
    ∫⁻ x, f (u x) ∂μ ≤ ∑ a, regIntegral A (Zs a) n P (S a) f := by sorry
