-- Prove2me | Theorems.hex_e9.hex_83.Thm_PI_LevelKSplit_W_NCA_normal_conjugation_all
-- name    : PI.LevelKSplit.W.NCA.normal_conjugation_all
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T12:40:11.756695+00:00
-- url     : https://prove2.me/theorems/e9834c9a-6fb8-496d-bea2-15874fa365f6
-- title:
--   NCA: normal conjugation all
-- statement:
--   The NCA construction uses the normal conjugation all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelSplitting/NCAsmM.lean#L136-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelSplitting/NCAsmM.lean#L136-L139

import Mathlib
import Definitions.hex_c5.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_NCAsmV
import Definitions.hex_fc.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_NCAsmM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LevelKSplit PI.LevelKSplit.W PI.LevelKSplit.W.NCA
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory Topology
open PI.LevelKSplit PI.LevelKSplit.W.NC PI.LevelKSplit.W.SemiA PI.VolSemiDirect.W
open scoped TensorProduct

theorem PI.LevelKSplit.W.NCA.normal_conjugation_all : NCAsmAll := by sorry
