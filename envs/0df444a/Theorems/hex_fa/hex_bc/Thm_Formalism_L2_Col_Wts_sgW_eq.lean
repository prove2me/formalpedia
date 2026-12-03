-- Prove2me | Theorems.hex_fa.hex_bc.Thm_Formalism_L2_Col_Wts_sgW_eq
-- name    : Formalism.L2.Col.Wts.sgW_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T05:31:24.850042+00:00
-- url     : https://prove2.me/theorems/fabc4105-508f-5005-9bba-48e158889d38
-- title:
--   Wts: sg W eq
-- statement:
--   The Wts construction uses the sg W eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L555-L560
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L555-L560

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions
open Formalism.L2.Col.Wts
variable {X : Fields} {Word : Type} {R : Ranks} (W : Wts X Word R)
variable {W}

theorem Formalism.L2.Col.Wts.sgW_eq (hW : W.Ok) (τ : X.Tau) (i : Fin (R.N R.m - 1)) :
    ((W.sgW τ).w i : ℚ) = (W.row τ).sgHC i.1 - rhoVec (R.N R.m - 1) i := by sorry
