-- Prove2me | Theorems.hex_fd.hex_dd.Thm_PI_IwaMeasEx_AfT_crd_tmul
-- name    : PI.IwaMeasEx.AfT.crd_tmul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:23:38.312043+00:00
-- url     : https://prove2.me/theorems/fddd2485-65bd-5bcf-aefa-1921fcafb6ce
-- title:
--   Af T: crd tmul
-- statement:
--   The Af T construction uses the crd tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/T2SpaceFiniteAdelesExt.lean#L221-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/T2SpaceFiniteAdelesExt.lean#L221-L222

import Definitions.hex_9c.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_SecondCountableOfOpenSubgroups
import Definitions.hex_96.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdelesExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.AfT
open NumberField IsDedekindDomain Matrix Topology Filter
open scoped TensorProduct
open Formalism.MainNotions.S
variable (I : AutInst)
variable {ι : Type} [Fintype ι] (b : Module.Basis ι I.F I.E)

theorem PI.IwaMeasEx.AfT.crd_tmul (j : ι) (x : I.E) (a : Af I.F) : crd I b j (x ⊗ₜ[I.F] a) = b.repr x j • a := by sorry
