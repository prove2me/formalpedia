-- Prove2me | Theorems.hex_e4.hex_60.Thm_GlobalTheory_intOff_finset_prod
-- name    : GlobalTheory.intOff_finset_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:35:22.165904+00:00
-- url     : https://prove2.me/theorems/e460ba02-6d67-53b5-8bc9-f5e2c4a1e87b
-- title:
--   Global Theory: int Off finset prod
-- statement:
--   The Global Theory construction uses the int Off finset prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PrecedingStepDatumIntegralAwayFromLevels.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PrecedingStepDatumIntegralAwayFromLevels.lean#L9-L16

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_21.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralAwayFromMovedLocalDatumStatement
import Definitions.hex_e5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrecedingStepDatumIntegralAwayFromLevels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.DIV Classical
open GlobalTheory

theorem GlobalTheory.intOff_finset_prod {S : Finset ℕ} {κ : Type} (s : Finset κ) (f : κ → ℂ) (h : ∀ k ∈ s, IntOff S (f k)) :
    IntOff S (∏ k ∈ s, f k) := by sorry
