-- Prove2me | Theorems.hex_e4.hex_c8.Thm_PositivityTheory_AdelicQuotientData_SeparatedThetaSum_core
-- name    : PositivityTheory.AdelicQuotientData.SeparatedThetaSum.core
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:29:48.850011+00:00
-- url     : https://prove2.me/theorems/e4c8047b-d1c3-59d0-9e85-d51904efe628
-- title:
--   Separated Theta Sum: core
-- statement:
--   The Separated Theta Sum construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/SeparatedThetaSum.lean#L138-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/SeparatedThetaSum.lean#L138-L174

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_1e.hex_fc.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_SepSum
import Definitions.hex_a1.hex_25.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_SeparatedThetaSum
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.SeparatedThetaSum
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
open Classical

theorem PositivityTheory.AdelicQuotientData.SeparatedThetaSum.core {ι X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C0 : ℝ)
    (hsep : ∀ ρ : ℝ, 0 < ρ → ∀ P : Finset X, (∀ p ∈ P, ρ ≤ ‖p‖) → (∀ p ∈ P, ∀ q ∈ P, p ≠ q → ρ ≤ ‖p - q‖) →
      ∑ p ∈ P, ((1 + ‖p‖) ^ (Module.finrank ℝ X + 1))⁻¹ ≤ C0 * (ρ ^ Module.finrank ℝ X)⁻¹)
    (z : ι → X) (p : ι → Prop) (ρ : ℝ) (hρ : 0 < ρ) (hn : ∀ i, p i → ρ ≤ ‖z i‖)
    (hs : ∀ i j, p i → p j → i ≠ j → ρ ≤ ‖z i - z j‖) (m : ℕ) :
    ∑' i, ENNReal.ofReal (if p i then ((1 + ‖z i‖) ^ (Module.finrank ℝ X + 1 + m))⁻¹ else 0) ≤
      ENNReal.ofReal (C0 * (ρ ^ Module.finrank ℝ X)⁻¹ * ((1 + ρ) ^ m)⁻¹) := by sorry
