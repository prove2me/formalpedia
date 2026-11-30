-- Prove2me | Theorems.hex_e2.hex_78.Thm_PI_UnitaryGroupMassFormula_CntFormula_sig_smul
-- name    : PI.UnitaryGroupMassFormula.CntFormula.sig_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:59:36.852055+00:00
-- url     : https://prove2.me/theorems/e27841f0-88eb-42b9-9f79-53eb3224bc8d
-- title:
--   Cnt Formula: sig smul
-- statement:
--   The Cnt Formula construction uses the sig smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DensGSC.lean#L74-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DensGSC.lean#L74-L76

import Mathlib
import Definitions.hex_34.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGSO
import Definitions.hex_23.hex_f3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGSC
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
open Formalism.MainNotions.S ValuativeRel
variable {F : Type} [Field F] {E : Type} [CommRing E] [Algebra F E]
variable {V : Type} [AddCommGroup V] [Module E V]

theorem PI.UnitaryGroupMassFormula.CntFormula.sig_smul (e : E ≃ₐ[F] F × F) {n : ℕ} (β : Module.Basis (Fin n) E V) (a : E) (x : V) :
    sig e β (a • x) = ((e a).1 • (sig e β x).1, (e a).2 • (sig e β x).2) := by sorry
