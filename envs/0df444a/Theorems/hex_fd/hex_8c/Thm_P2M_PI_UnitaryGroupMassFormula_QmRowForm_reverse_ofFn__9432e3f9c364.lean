-- Prove2me | Theorems.hex_fd.hex_8c.Thm_P2M_PI_UnitaryGroupMassFormula_QmRowForm_reverse_ofFn__9432e3f9c364
-- name    : P2M_PI_UnitaryGroupMassFormula_QmRowForm_reverse_ofFn__9432e3f9c364
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T07:41:16.288739+00:00
-- url     : https://prove2.me/theorems/fd8ccb99-da02-536d-acf6-80c414c59578
-- title:
--   P2 M PI Unitary Group Mass Formula Qm Row Form reverse of Fn  9432e3f9c364: P2 M PI Unitary Group Mass Formula Qm Row Form reverse of Fn  9432e3f9c364
-- statement:
--   The P2 M PI Unitary Group Mass Formula Qm Row Form reverse of Fn  9432e3f9c364 construction uses the P2 M PI Unitary Group Mass Formula Qm Row Form reverse of Fn  9432e3f9c364 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RowFormPermutationSplit/DoubleRowIncreasing.lean#L30-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RowFormPermutationSplit/DoubleRowIncreasing.lean#L30-L38

import Definitions.hex_7e.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RowFormPermutationSplit_Development
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_6f.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RowFormPermutationSplit_DoubleRowIncreasing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Formalism.REAL
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.QmRowForm

theorem P2M_PI_UnitaryGroupMassFormula_QmRowForm_reverse_ofFn__9432e3f9c364 {α : Type*} {t : ℕ} (f : Fin t → α) :
    (List.ofFn f).reverse = List.ofFn (fun k => f (Fin.rev k)) := by sorry

alias «PI».«UnitaryGroupMassFormula».«QmRowForm».«reverse_ofFn'» := P2M_PI_UnitaryGroupMassFormula_QmRowForm_reverse_ofFn__9432e3f9c364
