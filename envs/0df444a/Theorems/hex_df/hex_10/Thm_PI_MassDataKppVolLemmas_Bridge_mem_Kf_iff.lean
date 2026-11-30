-- Prove2me | Theorems.hex_df.hex_10.Thm_PI_MassDataKppVolLemmas_Bridge_mem_Kf_iff
-- name    : PI.MassDataKppVolLemmas.Bridge_mem_Kf_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T07:23:10.812247+00:00
-- url     : https://prove2.me/theorems/df10806b-61b3-4aba-931a-5f0872832822
-- title:
--   Mass Data Kpp Vol Lemmas: Bridge mem Kf iff
-- statement:
--   The Mass Data Kpp Vol Lemmas construction uses the Bridge mem Kf iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/Bridge.lean#L84-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/Bridge.lean#L84-L91

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_73.hex_26.Def_Formalism_PeriodIntegrals_AdBridgeSteps
import Definitions.hex_0c.hex_b3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BridgeFinK
import Definitions.hex_08.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_Bridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.MassDataKppVolLemmas
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures NumberField IsDedekindDomain Formalism.L2.SG.AdBridge
open scoped TensorProduct Matrix
open Formalism.MainNotions.S (AutInst)
variable (I : AutInst) (hb : AdBridgeIso I)

theorem PI.MassDataKppVolLemmas.Bridge_mem_Kf_iff (x : I.Gf) :
    tf I hb x ∈ Kf I.cm.sig I.J (I.L : Set (Fin I.n → I.E)) ↔ x ∈ I.Kset := by sorry
