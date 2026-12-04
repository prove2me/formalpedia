-- Prove2me | Theorems.hex_f4.hex_fe.Thm_GlobalTheory_T_exists_baseIdempotent_of_splitIdempotentSum
-- name    : GlobalTheory.T.exists_baseIdempotent_of_splitIdempotentSum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:08:27.856968+00:00
-- url     : https://prove2.me/theorems/f4febb3f-8c65-5156-93bc-46f9ae83cc51
-- title:
--   T: exists base Idempotent of split Idempotent Sum
-- statement:
--   The T construction uses the exists base Idempotent of split Idempotent Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsBaseIdempotentOfSplitIdempotentSumStatement.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsBaseIdempotentOfSplitIdempotentSumStatement.lean#L11-L13

import Mathlib
import Definitions.hex_52.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsBaseIdempotentOfSplitIdempotentSum
import Mathlib
import Definitions.hex_1c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ActOOneResGCompl
import Definitions.hex_09.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsBaseIdempotentOfSplitIdempotentSumStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix ValuativeRel GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RootEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.TopLevelInv
open Formalism.IndefR.Fin.LevelGroupLemmas (resG detAt)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_baseIdempotent_of_splitIdempotentSum : ∀ {D : D7} {P : Finset (Pl D.host.E)} {e : AE D}, IsIdemSum e P →
    ∃ ε : AF D.host.F, IsIdempotentElem ε ∧ algebraMap (AF D.host.F) (AE D) ε = e + cA D e := by sorry
