-- Prove2me | Theorems.hex_e8.hex_e1.Thm_GlobalTheory_Chamber_DampedCone_gen_mem
-- name    : GlobalTheory.Chamber.DampedCone.gen_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:02:15.816459+00:00
-- url     : https://prove2.me/theorems/e8e1919a-c5cc-4a66-bcb1-e4f410c732e5
-- title:
--   Damped Cone: gen mem
-- statement:
--   The Damped Cone construction uses the gen mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExponentialGammaIntegralFormula.lean#L249-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExponentialGammaIntegralFormula.lean#L249-L252

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_7f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExponentialGammaIntegralFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset GlobalTheory.Chamber
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.DampedCone
variable {k : ℕ}
variable {P S R : Finset (SV k)}

theorem GlobalTheory.Chamber.DampedCone.gen_mem (hSP : S ⊆ P) (hRS : R ⊆ S) : ∀ i, gen P S R i ∈ aMQ (aP P) R := by sorry
