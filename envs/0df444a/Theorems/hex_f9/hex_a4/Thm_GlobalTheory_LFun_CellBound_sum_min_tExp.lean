-- Prove2me | Theorems.hex_f9.hex_a4.Thm_GlobalTheory_LFun_CellBound_sum_min_tExp
-- name    : GlobalTheory.LFun.CellBound.sum_min_tExp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T19:46:33.004638+00:00
-- url     : https://prove2.me/theorems/f9a446bb-c012-5e1d-9ba6-91b8c11146be
-- title:
--   Cell Bound: sum min t Exp
-- statement:
--   The Cell Bound construction uses the sum min t Exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitaryIwasawaCellBoundSmallTorusDoubleCoset.lean#L126-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitaryIwasawaCellBoundSmallTorusDoubleCoset.lean#L126-L166

import Mathlib
import Definitions.hex_63.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeVecMemFixed
import Definitions.hex_5e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiJFrame
import Definitions.hex_c9.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryIwasawaCellBoundSmallTorusDoubleCoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.InertThetaCompare
open GlobalTheory GlobalTheory.LFun GlobalTheory.LFun.CellBound

theorem GlobalTheory.LFun.CellBound.sum_min_tExp {n : ℕ} (a : Fin (n / 2) → ℤ) :
    ∑ j, min (tExp n (n / 2) a j) 0 = -∑ i, |a i| := by sorry
