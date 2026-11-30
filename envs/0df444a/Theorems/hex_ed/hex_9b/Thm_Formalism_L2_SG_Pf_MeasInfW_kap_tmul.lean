-- Prove2me | Theorems.hex_ed.hex_9b.Thm_Formalism_L2_SG_Pf_MeasInfW_kap_tmul
-- name    : Formalism.L2.SG.Pf.MeasInfW.kap_tmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T06:39:07.386486+00:00
-- url     : https://prove2.me/theorems/ed9bb287-2748-4f73-b5d5-e53b6801e8f4
-- title:
--   Meas Inf W: kap tmul
-- statement:
--   The Meas Inf W construction uses the kap tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InfiniteMeasureTransfer/ContinuousEvI.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InfiniteMeasureTransfer/ContinuousEvI.lean#L43-L45

import Mathlib
import Definitions.hex_3a.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_MeasInfCut
import Definitions.hex_e3.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FundamentalEquivalence_FundamentalContinuity_AdelicIsomorphismStatement
import Definitions.hex_53.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_ContinuousEvI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.L2.SG.AdBridge
open scoped TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.MainNotions.S (AutInst uMat)
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MeasInfW
variable (I : AutInst)

theorem Formalism.L2.SG.Pf.MeasInfW.kap_tmul (a : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF I.F) (x : I.E) : kap I (a ⊗ₜ[I.F] x) = a.1 ⊗ₜ[I.F] x := by sorry
