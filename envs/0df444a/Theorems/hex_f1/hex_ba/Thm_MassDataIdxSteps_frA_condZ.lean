-- Prove2me | Theorems.hex_f1.hex_ba.Thm_MassDataIdxSteps_frA_condZ
-- name    : MassDataIdxSteps.frA_condZ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:18:30.924105+00:00
-- url     : https://prove2.me/theorems/f1baacbf-e34b-5cc4-97f7-2c6e931f8233
-- title:
--   Mass Data Idx Steps: fr A cond Z
-- statement:
--   The Mass Data Idx Steps construction uses the fr A cond Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ReductionImageOfAdapted.lean#L27-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ReductionImageOfAdapted.lean#L27-L35

import Definitions.hex_8f.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LocCongIffEnt
import Definitions.hex_50.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ReductionImageOfAdapted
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
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm MassDataIdxRed MassDataIdxSpl Matrix
  MassDataIdxFrA
open scoped TensorProduct
variable {r k : ℕ}

theorem MassDataIdxSteps.frA_condZ (i : Formalism.FourierDecayAlt.S3.Idx r k) :
    (∀ a' : Fin (r + 1), a' < Fin.last r → i ≠ pe a') ↔ i ∉ (Sum.inl '' Set.univ) := by sorry
