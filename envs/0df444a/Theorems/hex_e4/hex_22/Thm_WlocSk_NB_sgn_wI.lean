-- Prove2me | Theorems.hex_e4.hex_22.Thm_WlocSk_NB_sgn_wI
-- name    : WlocSk.NB.sgn_wI
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:29:10.31713+00:00
-- url     : https://prove2.me/theorems/e422cf23-3e4c-5b2a-b221-3cc714477bf6
-- title:
--   NB: sgn w I
-- statement:
--   The NB construction uses the sgn w I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/DDMulApply.lean#L64-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/DDMulApply.lean#L64-L67

import Definitions.hex_30.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_ColOfLeftInv
import Definitions.hex_f3.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_DDMulApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants
noncomputable section
open WlocSk WlocSk.NB
variable {k r : ℕ}

theorem WlocSk.NB.sgn_wI (j : Fin (k + 1)) : UnitaryGroupBasics.sgn k r (wI k r j) = dD k j j := by sorry
