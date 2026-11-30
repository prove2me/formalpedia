-- Prove2me | Theorems.hex_e3.hex_ac.Thm_Formalism_MainNotions_DIV_Cons_kaWt_small
-- name    : Formalism.MainNotions.DIV.Cons.kaWt_small
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T10:45:31.136046+00:00
-- url     : https://prove2.me/theorems/e3ac3b75-06e4-433c-ac69-58453abe4146
-- title:
--   Cons: ka Wt small
-- statement:
--   The Cons construction uses the ka Wt small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AbelianOpenPart/KaSmallNonpos.lean#L290-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AbelianOpenPart/KaSmallNonpos.lean#L290-L295

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_6a.hex_9c.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_LiftErrorLocal
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_6c.hex_b2.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_KaSmallNonpos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Cons
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions

theorem Formalism.MainNotions.DIV.Cons.kaWt_small (D : D7) (hK : DV.KapDef D) (hn : Even D.R.nV) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m)
    (τ : D.what₂.Tau) (c : Fin (D.R.sigW j).2) :
    ((kaWt D hK hn j).aM τ c : ℤ) = -D.what₂.kaSmall j τ (Fin.rev c) := by sorry
