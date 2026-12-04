-- Prove2me | Theorems.hex_fc.hex_93.Thm_GlobalTheory_AdjDatumMove_fin_move
-- name    : GlobalTheory.AdjDatumMove.fin_move
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:16:11.916559+00:00
-- url     : https://prove2.me/theorems/fc936346-2845-5cb2-83bd-c628fe6486b6
-- title:
--   Adj Datum Move: fin move
-- statement:
--   The Adj Datum Move construction uses the fin move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdjointHalfDatumStabilizerPairMove.lean#L234-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdjointHalfDatumStabilizerPairMove.lean#L234-L244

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

theorem GlobalTheory.AdjDatumMove.fin_move (V : HSp D) (β : GL (Fin V.rank) (Lev.EAf D)) {g : GA D V}
    {y : GL (Fin V.rank) (Formalism.L2.Herm.intAf D.host.F D.host.E)} (hy : frGL β y = finE V g) :
    (β⁻¹).val * (Formalism.L2.Theta.mt V g).map (toEAf D) = (intGL _ _ _ y).val * (β⁻¹).val ∧
      (Formalism.L2.Theta.mt V g).map (toEAf D) * β.val = β.val * (intGL _ _ _ y).val := by sorry
