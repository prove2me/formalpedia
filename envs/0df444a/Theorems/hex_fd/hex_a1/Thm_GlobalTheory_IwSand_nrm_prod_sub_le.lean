-- Prove2me | Theorems.hex_fd.hex_a1.Thm_GlobalTheory_IwSand_nrm_prod_sub_le
-- name    : GlobalTheory.IwSand.nrm_prod_sub_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:30:42.102126+00:00
-- url     : https://prove2.me/theorems/fda1e84e-178e-5859-9db9-daaee9f5dea6
-- title:
--   Iw Sand: nrm prod sub le
-- statement:
--   The Iw Sand construction uses the nrm prod sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaProductGaugeSandwichNearOne.lean#L85-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaProductGaugeSandwichNearOne.lean#L85-L119

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_05.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CutOutSubgroupTangentSecondOrderHilbertSchmidtStatement
import Definitions.hex_2d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaProductGaugeSandwichNearOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
open GlobalTheory GlobalTheory.IwSand
variable {n : ℕ}

theorem GlobalTheory.IwSand.nrm_prod_sub_le (a b c X Y Z : Matrix (Fin n) (Fin n) ℂ) (s : ℝ) (hs1 : s ≤ 1) (ha : nrm (a - 1) ≤ s)
    (hb : nrm (b - 1) ≤ s) (hc : nrm (c - 1) ≤ s) (hX : nrm (a - 1 - X) ≤ s ^ 2) (hY : nrm (b - 1 - Y) ≤ s ^ 2)
    (hZ : nrm (c - 1 - Z) ≤ s ^ 2) : nrm (a * b * c - 1 - (X + Y + Z)) ≤ 7 * s ^ 2 := by sorry
