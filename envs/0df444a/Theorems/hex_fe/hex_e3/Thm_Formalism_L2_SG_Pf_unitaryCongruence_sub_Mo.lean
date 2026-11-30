-- Prove2me | Theorems.hex_fe.hex_e3.Thm_Formalism_L2_SG_Pf_unitaryCongruence_sub_Mo
-- name    : Formalism.L2.SG.Pf.unitaryCongruence.sub_Mo
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T05:16:45.07294+00:00
-- url     : https://prove2.me/theorems/fee3d5cf-77d4-45ce-9d9b-9bdad9137c2f
-- title:
--   unitary Congruence: sub Mo
-- statement:
--   The unitary Congruence construction uses the sub Mo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LevelSubgroupCharacterUnitary.lean#L49-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LevelSubgroupCharacterUnitary.lean#L49-L51

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.unitaryCongruence
open MeasureTheory NumberField Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
variable (I : AutInst)

theorem Formalism.L2.SG.Pf.unitaryCongruence.sub_Mo {g : ℕ} {S : Set (VA I)} : S ⊆ Mo I g S := by sorry
