-- Prove2me | Theorems.hex_ea.hex_3d.Thm_PI_UnitaryGroupMassFormula_CntFormula_fixedOK_of_rows
-- name    : PI.UnitaryGroupMassFormula.CntFormula.fixedOK_of_rows
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:46:35.228127+00:00
-- url     : https://prove2.me/theorems/ea3ded4e-f7f0-5458-9c65-3011b6661ed6
-- title:
--   Cnt Formula: fixed OK of rows
-- statement:
--   The Cnt Formula construction uses the fixed OK of rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/OFRepTop.lean#L13-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/OFRepTop.lean#L13-L40

import Mathlib
import Definitions.hex_ca.hex_f5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OFRepGood
import Definitions.hex_20.hex_62.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OFRepTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.UnitaryGroupMassFormula.CntFormula.fixedOK_of_rows (D : Formalism.BasicNotions.D7) (u : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS (Tn u))
    (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)) (hR : RowsOf u F0 what₂) {Λ : Submodule (𝓞 D.host.E) (VS D).V}
    (hΛ : Λ ∈ what₂) : FixedOK D F0 Λ := by sorry
