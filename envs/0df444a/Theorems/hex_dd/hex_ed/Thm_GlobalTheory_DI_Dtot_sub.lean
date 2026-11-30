-- Prove2me | Theorems.hex_dd.hex_ed.Thm_GlobalTheory_DI_Dtot_sub
-- name    : GlobalTheory.DI.Dtot_sub
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T22:49:33.286287+00:00
-- url     : https://prove2.me/theorems/ddedc944-73e6-4240-bf74-8ffe99be8de5
-- title:
--   DI: Dtot sub
-- statement:
--   The DI construction uses the Dtot sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechAndTotalDifferentialAdditiveSquareZero.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechAndTotalDifferentialAdditiveSquareZero.lean#L47-L50

import Definitions.hex_bc.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFlatLift
import Definitions.hex_28.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechAndTotalDifferentialAdditiveSquareZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.DI
variable {ι : Type} [LinearOrder ι] {E : Type} [AddCommGroup E]

theorem GlobalTheory.DI.Dtot_sub (d : E →+ E) (c c' : Finset ι → E) : Dtot d (c - c') = Dtot d c - Dtot d c' := by sorry
