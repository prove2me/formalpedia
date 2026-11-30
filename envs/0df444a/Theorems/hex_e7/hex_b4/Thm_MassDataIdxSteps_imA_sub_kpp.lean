-- Prove2me | Theorems.hex_e7.hex_b4.Thm_MassDataIdxSteps_imA_sub_kpp
-- name    : MassDataIdxSteps.imA_sub_kpp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:10:55.977024+00:00
-- url     : https://prove2.me/theorems/e7b4dc31-b6f0-5b59-a6dc-14fa22f754be
-- title:
--   Mass Data Idx Steps: im A sub kpp
-- statement:
--   The Mass Data Idx Steps construction uses the im A sub kpp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ImASubKpp.lean#L64-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ImASubKpp.lean#L64-L99

import Definitions.hex_32.hex_6b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImAScPOneInt
import Definitions.hex_9e.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImASubKpp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm PI.MassDataKppVolLemmas
open scoped TensorProduct Matrix
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I)

theorem MassDataIdxSteps.imA_sub_kpp (p : TypX X) : {y | y ∈ KvX X p ∧ LocCong X p y} ⊆ KppX X hb p := by sorry
