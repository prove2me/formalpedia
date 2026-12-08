-- Prove2me | Theorems.hex_f0.hex_bf.Thm_Formalism_L2_Col_GFamS_Ev_emb_li
-- name    : Formalism.L2.Col.GFamS.Ev.emb_li
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T01:26:33.533823+00:00
-- url     : https://prove2.me/theorems/f0bf5e9c-d1e7-541e-b736-9ecfd649f20b
-- title:
--   Ev: emb li
-- statement:
--   The Ev construction uses the emb li property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/GFamSEv.lean#L248-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/GFamSEv.lean#L248-L264

import Mathlib
import Definitions.hex_a9.hex_8a.Def_Formalism_LocalToGlobal_Columns_GFamEv
import Definitions.hex_97.hex_da.Def_Formalism_LocalToGlobal_Columns_GFamSH
import Definitions.hex_c9.hex_ba.Def_Formalism_LocalToGlobal_Columns_GFamSEv
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_b5.hex_2e.Thm_Formalism_L2_Col_GFam_Ev_emb_li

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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms
open Formalism.L2.Col.GFamS
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.L2.Col.GFamS.Ev
variable {F : GFamS K} {σ : K →+* ℂ} (E : F.Ev σ)

theorem Formalism.L2.Col.GFamS.Ev.emb_li (h : F.Ok) {κ : Type} (v : κ → F.Forms) (hv : LinearIndependent K v) :
    LinearIndependent ℂ fun a => E.emb (v a) := by sorry
