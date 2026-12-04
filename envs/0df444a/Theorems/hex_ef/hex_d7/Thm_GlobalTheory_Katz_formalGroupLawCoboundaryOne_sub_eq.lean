-- Prove2me | Theorems.hex_ef.hex_d7.Thm_GlobalTheory_Katz_formalGroupLawCoboundaryOne_sub_eq
-- name    : GlobalTheory.Katz.formalGroupLawCoboundaryOne_sub_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:18:48.882654+00:00
-- url     : https://prove2.me/theorems/efd712be-7982-5ef9-a63e-1be11a6372ea
-- title:
--   Katz: formal Group Law Coboundary One sub eq
-- statement:
--   The Katz construction uses the formal Group Law Coboundary One sub eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiLogarithmEqPSmulAddIntegral.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiLogarithmEqPSmulAddIntegral.lean#L27-L32

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_28.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KatzQuasiIntegralCriterionStatement
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPowerSeriesReductionModPrimeRulesStatement
import Definitions.hex_6f.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReductionCommutesFormalGroupLawCoboundariesStatement
import Definitions.hex_4d.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmEqPSmulAddIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Katz

theorem GlobalTheory.Katz.formalGroupLawCoboundaryOne_sub_eq {R : Type} [CommRing R] {d : ℕ} {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R}
    (h : ∀ i, constantCoeff (μ i) = 0) (f g : MvPowerSeries (Fin d) R) :
    cob1 μ (f - g) = cob1 μ f - cob1 μ g := by sorry
