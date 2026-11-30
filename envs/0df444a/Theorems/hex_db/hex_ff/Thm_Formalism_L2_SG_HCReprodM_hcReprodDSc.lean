-- Prove2me | Theorems.hex_db.hex_ff.Thm_Formalism_L2_SG_HCReprodM_hcReprodDSc
-- name    : Formalism.L2.SG.HCReprodM.hcReprodDSc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:31:41.8071+00:00
-- url     : https://prove2.me/theorems/dbff9340-7a73-597a-9f68-7babd7b061e1
-- title:
--   HCReprod M: hc Reprod DSc
-- statement:
--   The HCReprod M construction uses the hc Reprod DSc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/HCReprodM.lean#L71-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/HCReprodM.lean#L71-L82

import Mathlib
import Definitions.hex_86.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_Admissible
import Definitions.hex_d0.hex_d5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HCReprodM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.MainNotions.S Formalism.MainNotions.BridgeCPX
open scoped InnerProductSpace
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.HCReprodM

theorem Formalism.L2.SG.HCReprodM.hcReprodDSc : HCReprodDSc := by sorry
