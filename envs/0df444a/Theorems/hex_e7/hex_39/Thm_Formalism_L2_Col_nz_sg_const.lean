-- Prove2me | Theorems.hex_e7.hex_39.Thm_Formalism_L2_Col_nz_sg_const
-- name    : Formalism.L2.Col.nz_sg_const
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:44:16.926674+00:00
-- url     : https://prove2.me/theorems/e7392c4d-e3ea-5238-8c0d-d7290a4925a1
-- title:
--   Col: nz sg const
-- statement:
--   The Col construction uses the nz sg const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZw.lean#L162-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZw.lean#L162-L169

import Mathlib
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_a8.hex_46.Def_Formalism_LocalToGlobal_Columns_RowFormsNZw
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
variable {X : Fields} {Word : Type} {R : Ranks} {W : Wts X Word R}

theorem Formalism.L2.Col.nz_sg_const (hW : W.Ok) (τ : X.Tau) (a b : Fin (R.N R.m - 1)) (ha : R.r ≤ a.1) (hb : R.r ≤ b.1)
    (hab : coarse R.r (List.replicate R.m R.t) a.1 = coarse R.r (List.replicate R.m R.t) b.1) :
    (W.sgTrue τ).w (posX R a) = (W.sgTrue τ).w (posX R b) := by sorry
