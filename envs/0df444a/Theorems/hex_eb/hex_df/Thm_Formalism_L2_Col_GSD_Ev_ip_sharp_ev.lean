-- Prove2me | Theorems.hex_eb.hex_df.Thm_Formalism_L2_Col_GSD_Ev_ip_sharp_ev
-- name    : Formalism.L2.Col.GSD.Ev.ip_sharp_ev
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T06:14:46.09735+00:00
-- url     : https://prove2.me/theorems/ebdf306d-97cf-56da-9475-d8fb3eb9dba3
-- title:
--   Ev: ip sharp ev
-- statement:
--   The Ev construction uses the ip sharp ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedPer.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedPer.lean#L20-L21

import Definitions.hex_8c.hex_ea.Def_Formalism_LocalToGlobal_Columns_TiedValFi
import Definitions.hex_b3.hex_4e.Def_Formalism_LocalToGlobal_Columns_RecordInst
import Definitions.hex_ca.hex_6d.Def_Formalism_LocalToGlobal_Columns_TiedPer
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

theorem Formalism.L2.Col.GSD.Ev.ip_sharp_ev (hG : IsUnit E.gram.det) (ℓ : S.V →ₛₗ[σ] ℂ) (x : S.V) : E.ip (E.sharp ℓ) (E.ev x) = ℓ x := by sorry
