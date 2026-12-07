-- Prove2me | Theorems.hex_f2.hex_b2.Thm_GlobalTheory_T_partial_fourier_open_subgroup_support
-- name    : GlobalTheory.T.partial_fourier_open_subgroup_support
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:52:21.016803+00:00
-- url     : https://prove2.me/theorems/f2b2479e-c83c-583c-b01b-b68a497339c1
-- title:
--   T: partial fourier open subgroup support
-- statement:
--   The T construction uses the partial fourier open subgroup support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PartialFourierOpenSubgroupSupportStatement.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PartialFourierOpenSubgroupSupportStatement.lean#L8-L16

import Mathlib
import Definitions.hex_fa.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialFourierOpenSubgroupSupport
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_34.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialFourierOpenSubgroupSupportStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.WeilM GlobalTheory.AdelicU Filter Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.partial_fourier_open_subgroup_support : ∀ {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] (ψ : AddChar (AF F) ℂ),
    GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsStd ψ → ∀ Φ ∈ GlobalTheory.WeilM.schA F κ,
    ∃ Mo : AddSubgroup (κ → Af F), IsOpen (Mo : Set (κ → Af F)) ∧
      ∀ μ : @MeasureTheory.Measure (κ → AF F) (borel _), @MeasureTheory.Measure.IsAddHaarMeasure _ _ _ (borel _) μ →
      ∀ w l : (κ → AF F) × (κ → AF F), (∀ i, (l.1 i).1 = 0 ∧ (l.2 i).1 = 0) →
        (fun i => (l.1 i).2) ∈ Mo → (fun i => (l.2 i).2) ∈ Mo →
        @MeasureTheory.integral _ ℂ _ _ (borel _) μ (fun x => Φ x * starRingEnd ℂ (GlobalTheory.WeilM.schr ψ (w + l) Φ x)) =
          @MeasureTheory.integral _ ℂ _ _ (borel _) μ (fun x => Φ x * starRingEnd ℂ (GlobalTheory.WeilM.schr ψ w Φ x)) := by sorry
