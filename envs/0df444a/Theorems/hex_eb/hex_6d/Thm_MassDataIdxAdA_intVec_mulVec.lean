-- Prove2me | Theorems.hex_eb.hex_6d.Thm_MassDataIdxAdA_intVec_mulVec
-- name    : MassDataIdxAdA.intVec_mulVec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:25:56.214864+00:00
-- url     : https://prove2.me/theorems/eb6dc033-fb10-579e-80af-7f2e8aca60a5
-- title:
--   Mass Data Idx Ad A: int Vec mul Vec
-- statement:
--   The Mass Data Idx Ad A construction uses the int Vec mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/SecondCoordsMulGL.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/SecondCoordsMulGL.lean#L19-L22

import Definitions.hex_ff.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ExistsGlOfLeftInv
import Definitions.hex_f7.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_FrAIntReindex
import Definitions.hex_eb.hex_4a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsMulGL
import Theorems.hex_57.hex_12.Thm_MassDataIdxFrA_intVec_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxAdA
open Matrix
variable {K : Type*} [Field K] (O : ValuationSubring K) {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem MassDataIdxAdA.intVec_mulVec {M : Matrix ι ι K} (hM : ∀ i j, M i j ∈ O) {w : ι → K} (hw : ∀ i, w i ∈ O) (i : ι) :
    (M *ᵥ w) i ∈ O := by sorry
