-- Prove2me | Theorems.hex_f7.hex_71.Thm_WlocSk_UnitaryGroupBasics_sgn_tau
-- name    : WlocSk.UnitaryGroupBasics.sgn_tau
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:22:26.585992+00:00
-- url     : https://prove2.me/theorems/f771c14d-acf9-5016-8ad2-feeca19e33a8
-- title:
--   Unitary Group Basics: sgn tau
-- statement:
--   The Unitary Group Basics construction uses the sgn tau property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/ColOfLeftInv.lean#L107-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/ColOfLeftInv.lean#L107-L110

import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_d0.hex_d5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HCReprodM
import Definitions.hex_30.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_ColOfLeftInv
import Theorems.hex_62.hex_6b.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_sgn_tau

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S
noncomputable section
open WlocSk WlocSk.UnitaryGroupBasics
variable {k r : ℕ}

theorem WlocSk.UnitaryGroupBasics.sgn_tau (i : Fin (2 * r + k + 1)) : sgn k r (tau k r i) = sgn k r i := by sorry
