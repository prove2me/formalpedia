-- Prove2me | Theorems.hex_f2.hex_0f.Thm_MassDataIdxSteps_stImB_of
-- name    : MassDataIdxSteps.stImB_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:52:43.086134+00:00
-- url     : https://prove2.me/theorems/f20f42b6-d7a9-589a-921c-96eaf28e1a5c
-- title:
--   Mass Data Idx Steps: st Im B of
-- statement:
--   The Mass Data Idx Steps construction uses the st Im B of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ParabolicReductionImage.lean#L61-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ParabolicReductionImage.lean#L61-L88

import Definitions.hex_14.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_CardNuGZmod
import Definitions.hex_09.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_HaarIdx
import Definitions.hex_c3.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_GOfPrime
import Definitions.hex_14.hex_46.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ParabolicReductionImage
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
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I)

theorem MassDataIdxSteps.stImB_of (u : D.what₂.Word) (p : TypX X) (h : ParabolicReductionImage X u p) : StImB X u p := by sorry
