-- Prove2me | Theorems.hex_ed.hex_96.Thm_GlobalTheory_AdForm_sOp_zero_fun
-- name    : GlobalTheory.AdForm.sOp_zero_fun
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T02:16:40.168425+00:00
-- url     : https://prove2.me/theorems/ed963f3e-298a-5990-a9c1-c51ae1405819
-- title:
--   Ad Form: s Op zero fun
-- statement:
--   The Ad Form construction uses the s Op zero fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LevelPrimeOperatorsActRamifiedColumnsVanishing.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LevelPrimeOperatorsActRamifiedColumnsVanishing.lean#L11-L17

import Mathlib
import Definitions.hex_ed.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TwTrans
import Definitions.hex_dd.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PinColL
import Definitions.hex_f1.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelPrimeOperatorsActOnRamifiedColumnsStatement
import Definitions.hex_47.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ScalarFormsOnChartsOfTrueColumnTupleStatement
import Definitions.hex_1e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelPrimeOperatorsActRamifiedColumnsVanishing
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.L2.Forms NumberField Matrix GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.FinPl GlobalTheory.AdForm ValuativeRel IsLocalRing
open GlobalTheory GlobalTheory.AdForm
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.AdForm.sOp_zero_fun {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {p : SplitPt D k} {S : HSp D} {n : Type} [Fintype n] [DecidableEq n] (β : Frame p S n) (P : Pair k n) (q : Unif k)
    (χ : AddChar 𝓀[k] ℂ) (ε : 𝓀[k]ˣ) : sOp β P q χ ε 0 = 0 := by sorry
