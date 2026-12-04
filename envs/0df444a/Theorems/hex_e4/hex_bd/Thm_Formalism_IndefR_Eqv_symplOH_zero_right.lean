-- Prove2me | Theorems.hex_e4.hex_bd.Thm_Formalism_IndefR_Eqv_symplOH_zero_right
-- name    : Formalism.IndefR.Eqv.symplOH_zero_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:58:59.812714+00:00
-- url     : https://prove2.me/theorems/e4bd422a-3184-5bf9-a845-04829cf76c19
-- title:
--   Eqv: sympl OH zero right
-- statement:
--   The Eqv construction uses the sympl OH zero right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/SymplOHZeroRight.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/SymplOHZeroRight.lean#L20-L23

import Definitions.hex_5e.hex_c6.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContReal
import Definitions.hex_da.hex_1e.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SymplOHZeroRight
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
variable {D : D7} {S T : HSp D} {k : ℕ} {ψ : AddChar (AF D.host.F) ℂ}

theorem Formalism.IndefR.Eqv.symplOH_zero_right (x : WO S T) : symplOH S T x 0 = 0 := by sorry
