-- Prove2me | Theorems.hex_ee.hex_8d.Thm_PI_IwaMeasEx_AfT_exists_denom
-- name    : PI.IwaMeasEx.AfT.exists_denom
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:23:39.59348+00:00
-- url     : https://prove2.me/theorems/ee8d229d-c0b2-5af2-b079-1ccab64d9532
-- title:
--   Af T: exists denom
-- statement:
--   The Af T construction uses the exists denom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/T2SpaceFiniteAdelesExt.lean#L236-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/T2SpaceFiniteAdelesExt.lean#L236-L285

import Definitions.hex_9c.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_SecondCountableOfOpenSubgroups
import Definitions.hex_96.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdelesExt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e2.hex_3d.Thm_Formalism_HN_PlaceLattice_exists_denom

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

theorem PI.IwaMeasEx.AfT.exists_denom : ∃ D : ℕ, 1 ≤ D ∧ ∀ o : 𝓞 I.E, ∀ j : ι,
    ∃ r : 𝓞 I.F, (D : I.F) * b.repr (o : I.E) j = algebraMap (𝓞 I.F) I.F r := by sorry
