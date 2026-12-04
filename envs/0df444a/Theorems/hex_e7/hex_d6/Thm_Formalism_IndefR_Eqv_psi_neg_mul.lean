-- Prove2me | Theorems.hex_e7.hex_d6.Thm_Formalism_IndefR_Eqv_psi_neg_mul
-- name    : Formalism.IndefR.Eqv.psi_neg_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:25:20.534764+00:00
-- url     : https://prove2.me/theorems/e7d6b29e-986d-51cc-ab6a-d56b902a1a5a
-- title:
--   Eqv: psi neg mul
-- statement:
--   The Eqv construction uses the psi neg mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/Sobolev2.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/Sobolev2.lean#L15-L16

import Definitions.hex_15.hex_70.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SobDer
import Definitions.hex_6d.hex_99.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_Sobolev2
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
  IsDedekindDomain NumberField
open scoped TensorProduct ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D} {k : ℕ} {ψ : AddChar (AF D.host.F) ℂ}

theorem Formalism.IndefR.Eqv.psi_neg_mul (a : AF D.host.F) : ψ (-a) * ψ a = 1 := by sorry
