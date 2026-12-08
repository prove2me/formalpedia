-- Prove2me | Theorems.hex_e1.hex_48.Thm_Formalism_L2_Col_GSD_Ev_emb_bump
-- name    : Formalism.L2.Col.GSD.Ev.emb_bump
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T05:45:37.345412+00:00
-- url     : https://prove2.me/theorems/e1481bf0-6b8b-586c-962c-7fcd9f3f4a37
-- title:
--   Ev: emb bump
-- statement:
--   The Ev construction uses the emb bump property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValFi.lean#L82-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValFi.lean#L82-L89

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_8c.hex_ea.Def_Formalism_LocalToGlobal_Columns_TiedValFi
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
open Formalism.L2.Col.GSD Formalism.L2.Col.GSD.Ev
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K} {σ : K →+* ℂ} (E : S.Ev σ)
open Classical

theorem Formalism.L2.Col.GSD.Ev.emb_bump (h : S.Ok) (c : S.Cl) (v : S.V) (c' : S.Cl) :
    E.emb (bump h c v) c' = if c' = c then E.ev (avg h c v) else 0 := by sorry
