-- Prove2me | Theorems.hex_dc.hex_cc.Thm_GlobalTheory_LastColumnMove_colMapV_update_last
-- name    : GlobalTheory.LastColumnMove.colMapV_update_last
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:49:43.328932+00:00
-- url     : https://prove2.me/theorems/dccc66df-9603-5a55-882c-a73885db7635
-- title:
--   Last Column Move: col Map V update last
-- statement:
--   The Last Column Move construction uses the col Map V update last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ColMapVUpdateLast.lean#L48-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ColMapVUpdateLast.lean#L48-L74

import Mathlib
import Definitions.hex_bc.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowShiftTheta
import Definitions.hex_0c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompAtMtOfMemGfC
import Definitions.hex_04.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColMapVUpdateLast
import Theorems.hex_7f.hex_a4.Thm_GlobalTheory_HeckeParts_CentralRel_top
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.LastVertexInv
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory GlobalTheory.LastColumnMove

theorem GlobalTheory.LastColumnMove.colMapV_update_last : ∀ {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil} {U : Set T} (S : GridChoice W U) {t : T} (fs : ∀ j : Fin D.R.m, WO (G.pS (.top t j)) (G.pT (.top t j)) → ℂ) (x : ∀ j, FinPt G (.top j)) (g : FinPt G (.top D.R.m)),
    IsThetaFunO W.ψ (G.pS (.top t (lastIx D))) (G.pT (.top t (lastIx D))) (fs (lastIx D)) →
    colMapV S fs (Function.update x D.R.m (x D.R.m * g)) = colMapV S (Function.update fs (lastIx D) (colShift S t g (fs (lastIx D)))) x := by sorry
