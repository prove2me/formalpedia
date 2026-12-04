-- Prove2me | Theorems.hex_e4.hex_bf.Thm_Formalism_IndefR_Fin_comp_mk_periodic
-- name    : Formalism.IndefR.Fin.comp_mk_periodic
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:26:01.030761+00:00
-- url     : https://prove2.me/theorems/e4bf6ec1-19c3-53fe-a7db-c1e47dd02b94
-- title:
--   Fin: comp mk periodic
-- statement:
--   The Fin construction uses the comp mk periodic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/CharCompl.lean#L122-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/CharCompl.lean#L122-L126

import Definitions.hex_3f.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IntegrableOnOfPeriodic
import Definitions.hex_f4.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharCompl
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
  IsDedekindDomain NumberField Matrix Topology
open scoped TensorProduct ComplexConjugate Pointwise
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} (S T : HSp D)

theorem Formalism.IndefR.Fin.comp_mk_periodic (g : C(QO S T, ℂ)) (a : Matrix (Fin T.rank) (Fin S.rank) D.host.E) (z : MO S T) :
    g ((ratW T S a + z : MO S T) : QO S T) = g (z : QO S T) := by sorry
