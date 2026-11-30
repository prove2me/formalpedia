-- Prove2me | Theorems.hex_ee.hex_85.Thm_MassDataIdxStIm_flagC_reindex
-- name    : MassDataIdxStIm.flagC_reindex
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:18:42.08779+00:00
-- url     : https://prove2.me/theorems/ee850831-8a35-54e4-9a5f-b63ae3124bd2
-- title:
--   Mass Data Idx St Im: flag C reindex
-- statement:
--   The Mass Data Idx St Im construction uses the flag C reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/MemSsubIffFlagC.lean#L26-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/MemSsubIffFlagC.lean#L26-L54

import Definitions.hex_94.hex_ce.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_FrameMemSG
import Definitions.hex_92.hex_bd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondProjSplitMulVec
import Definitions.hex_14.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_StRedCore
import Definitions.hex_5a.hex_69.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MemSsubIffFlagC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxStIm
open Matrix Formalism.FourierDecayAlt.S3 Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub MassDataIdxSpl
open scoped TensorProduct
variable {K : Type} [Field K] {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] {m : ℕ}

theorem MassDataIdxStIm.flagC_reindex (e : n ≃ ι) (M : Matrix n n K) (v : Fin m → n → K) :
    FlagC (Matrix.reindex e e M) (fun b => v b ∘ e.symm) ↔ FlagC M v := by sorry
