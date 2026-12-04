-- Prove2me | Theorems.hex_ea.hex_f8.Thm_P2M_GlobalTheory_AdjDatumMove_isHalf_actO__689e6a0b0565
-- name    : P2M_GlobalTheory_AdjDatumMove_isHalf_actO__689e6a0b0565
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T13:57:50.771054+00:00
-- url     : https://prove2.me/theorems/eaf8eca7-2572-542d-847f-66ef005d55ce
-- title:
--   P2 M Global Theory Adj Datum Move is Half act O  689e6a0b0565: P2 M Global Theory Adj Datum Move is Half act O  689e6a0b0565
-- statement:
--   The P2 M Global Theory Adj Datum Move is Half act O  689e6a0b0565 construction uses the P2 M Global Theory Adj Datum Move is Half act O  689e6a0b0565 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdjointHalfDatumStabilizerPairMove.lean#L283-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdjointHalfDatumStabilizerPairMove.lean#L283-L290

import Mathlib
import Definitions.hex_34.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDetInt
import Definitions.hex_7b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointHalfDatumStabilizerPairMove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.VecInv
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdjDatumMove
variable {D : D7}

theorem P2M_GlobalTheory_AdjDatumMove_isHalf_actO__689e6a0b0565 {S T : HSp D} {e : AE D} (g : GA D S) (h : GA D T) {u : WO S T} (hu : IsHalf e u) :
    IsHalf e (actO S T g h u) := by sorry

alias «GlobalTheory».«AdjDatumMove».«isHalf_actO'» := P2M_GlobalTheory_AdjDatumMove_isHalf_actO__689e6a0b0565
