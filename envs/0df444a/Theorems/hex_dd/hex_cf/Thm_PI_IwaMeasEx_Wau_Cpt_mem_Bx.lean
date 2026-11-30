-- Prove2me | Theorems.hex_dd.hex_cf.Thm_PI_IwaMeasEx_Wau_Cpt_mem_Bx
-- name    : PI.IwaMeasEx.Wau.Cpt.mem_Bx
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:57:03.144443+00:00
-- url     : https://prove2.me/theorems/ddcf60a0-3482-5857-87ec-99a427dfe05c
-- title:
--   Cpt: mem Bx
-- statement:
--   The Cpt construction uses the mem Bx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/NatSmulMulEq.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/NatSmulMulEq.lean#L23-L28

import Definitions.hex_14.hex_3e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_ExistsDenLattice
import Definitions.hex_f4.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_NatSmulMulEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.Wau
open IsDedekindDomain NumberField Formalism.MainNotions.S Topology
open scoped TensorProduct Matrix
open PI.IwaMeasEx.Wau.Cpt
variable (I : AutInst)

theorem PI.IwaMeasEx.Wau.Cpt.mem_Bx {N : ℕ} (hN : 0 < N) {a : Af I.F} (ha : N • a ∈ Ohat I.F) : a ∈ Bx I N := by sorry
