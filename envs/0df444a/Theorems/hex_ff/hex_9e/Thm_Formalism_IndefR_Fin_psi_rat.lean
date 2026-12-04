-- Prove2me | Theorems.hex_ff.hex_9e.Thm_Formalism_IndefR_Fin_psi_rat
-- name    : Formalism.IndefR.Fin.psi_rat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:11:55.620518+00:00
-- url     : https://prove2.me/theorems/ff9e6310-ce9c-5401-bdcf-01d7d6ae8c34
-- title:
--   Fin: psi rat
-- statement:
--   The Fin construction uses the psi rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/IntegrableOnOfPeriodic.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/IntegrableOnOfPeriodic.lean#L36-L40

import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Definitions.hex_3f.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IntegrableOnOfPeriodic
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
  IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexConjugate
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ}

theorem Formalism.IndefR.Fin.psi_rat (hψ : IsStdChar D ψ (-1)) (S T : HSp D) (a b : Matrix (Fin T.rank) (Fin S.rank) D.host.E) :
    ψ (symplO S T (ratW T S a) (ratW T S b)) = 1 := by sorry
