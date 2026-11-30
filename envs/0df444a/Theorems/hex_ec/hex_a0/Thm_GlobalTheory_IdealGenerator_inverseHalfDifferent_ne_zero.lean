-- Prove2me | Theorems.hex_ec.hex_a0.Thm_GlobalTheory_IdealGenerator_inverseHalfDifferent_ne_zero
-- name    : GlobalTheory.IdealGenerator.inverseHalfDifferent_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:05:38.71496+00:00
-- url     : https://prove2.me/theorems/eca00d14-4a74-558a-aaaa-1a074bf2174a
-- title:
--   Ideal Generator: inverse Half Different ne zero
-- statement:
--   The Ideal Generator construction uses the inverse Half Different ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsGeneratorCmDifferentIdealScaled.lean#L112-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsGeneratorCmDifferentIdealScaled.lean#L112-L119

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_af.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGeneratorCmDifferentIdealScaled
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators nonZeroDivisors
open GlobalTheory GlobalTheory.IdealGenerator

theorem GlobalTheory.IdealGenerator.inverseHalfDifferent_ne_zero (D : D7) : D.host.AA0 ≠ 0 := by sorry
