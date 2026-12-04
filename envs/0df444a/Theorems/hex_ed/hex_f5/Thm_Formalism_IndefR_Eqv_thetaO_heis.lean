-- Prove2me | Theorems.hex_ed.hex_f5.Thm_Formalism_IndefR_Eqv_thetaO_heis
-- name    : Formalism.IndefR.Eqv.thetaO_heis
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:20:30.054058+00:00
-- url     : https://prove2.me/theorems/edf5f0ef-28c4-52cb-8403-ad22b7e4b376
-- title:
--   Eqv: theta O heis
-- statement:
--   The Eqv construction uses the theta O heis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/TransportedFrame.lean#L39-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/TransportedFrame.lean#L39-L74

import Definitions.hex_8a.hex_90.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_EFinSmulEqOfFinPart
import Definitions.hex_fe.hex_d6.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NormIterFderivApplyLe
import Definitions.hex_6b.hex_5d.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_TransportedFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField Filter Topology
open scoped TensorProduct ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D} {k : ℕ}

theorem Formalism.IndefR.Eqv.thetaO_heis {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) {f : WO S T → ℂ}
    (hf : IsThetaFunO ψ S T f) (w₀ : WO S T) (hw : eInf D • w₀ = w₀) : IsThetaFunO ψ S T (heisO ψ S T w₀ f) := by sorry
