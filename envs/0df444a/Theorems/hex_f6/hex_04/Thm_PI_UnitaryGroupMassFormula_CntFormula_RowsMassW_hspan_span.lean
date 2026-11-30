-- Prove2me | Theorems.hex_f6.hex_04.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_hspan_span
-- name    : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.hspan_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:28:26.704924+00:00
-- url     : https://prove2.me/theorems/f6044cfd-33ec-5281-9d4d-5de3c1131943
-- title:
--   Rows Mass W: hspan span
-- statement:
--   The Rows Mass W construction uses the hspan span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/RowClassOfSplit.lean#L146-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/RowClassOfSplit.lean#L146-L156

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_StabFSymmMemPerp
import Definitions.hex_90.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowClassOfSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.CntLocal
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
variable {F0}
variable {f : Fin D.R.rS → (VS D).V}

theorem PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.hspan_span (hf : IsDualF F0 f) {y y' : (VS D).V} (hy : y ∈ Submodule.span D.host.E (Set.range f))
    (hy' : y' ∈ Submodule.span D.host.E (Set.range f)) : (VS D).hT y y' = 0 := by sorry
