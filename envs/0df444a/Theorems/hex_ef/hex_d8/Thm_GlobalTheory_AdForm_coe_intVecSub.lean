-- Prove2me | Theorems.hex_ef.hex_d8.Thm_GlobalTheory_AdForm_coe_intVecSub
-- name    : GlobalTheory.AdForm.coe_intVecSub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T15:30:28.599738+00:00
-- url     : https://prove2.me/theorems/efd81f1b-65db-5f79-88a1-cac6a032c5e6
-- title:
--   Ad Form: coe int Vec Sub
-- statement:
--   The Ad Form construction uses the coe int Vec Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/StandardLatticeHomCompletionStableSplitIdempoten.lean#L20-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/StandardLatticeHomCompletionStableSplitIdempoten.lean#L20-L20

import Mathlib
import Definitions.hex_d3.hex_55.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TiedAt
import Definitions.hex_a2.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRatDatum
import Definitions.hex_2c.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitInt
import Definitions.hex_d1.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TensorOneApply
import Definitions.hex_f7.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardLatticeHomCompletionStableSplitIdempoten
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.SeeSaw GlobalTheory.AdForm GlobalTheory.LocMod
noncomputable section
open GlobalTheory GlobalTheory.AdForm

theorem GlobalTheory.AdForm.coe_intVecSub (D : D7) (n : ℕ) : ((intVecSub D n : Submodule _ _) : Set (Fin n → D.host.E)) = intVec D n := by sorry
