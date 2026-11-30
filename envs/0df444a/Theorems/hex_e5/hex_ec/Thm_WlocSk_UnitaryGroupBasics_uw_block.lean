-- Prove2me | Theorems.hex_e5.hex_ec.Thm_WlocSk_UnitaryGroupBasics_uw_block
-- name    : WlocSk.UnitaryGroupBasics.uw_block
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:12:25.658164+00:00
-- url     : https://prove2.me/theorems/e5ec7594-f020-5089-9f35-9df6c458af2b
-- title:
--   Unitary Group Basics: uw block
-- statement:
--   The Unitary Group Basics construction uses the uw block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/MulVecApplyOfRow.lean#L68-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/MulVecApplyOfRow.lean#L68-L74

import Definitions.hex_30.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_ColOfLeftInv
import Definitions.hex_f5.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_MulVecApplyOfRow
import Theorems.hex_94.hex_62.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_block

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

theorem WlocSk.UnitaryGroupBasics.uw_block {z : Fin (2 * r + k + 1) → ℂ}
    {h : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hh : h ∈ UWset k r z) :
    block k r h := by sorry
