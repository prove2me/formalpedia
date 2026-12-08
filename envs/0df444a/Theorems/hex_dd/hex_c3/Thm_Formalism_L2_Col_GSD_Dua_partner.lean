-- Prove2me | Theorems.hex_dd.hex_c3.Thm_Formalism_L2_Col_GSD_Dua_partner
-- name    : Formalism.L2.Col.GSD.Dua.partner
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T06:15:40.843093+00:00
-- url     : https://prove2.me/theorems/ddc3c068-6fff-5940-bef6-76e45354cf9f
-- title:
--   Dua: partner
-- statement:
--   The Dua construction uses the partner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedPer.lean#L104-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedPer.lean#L104-L117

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
open Formalism.L2.Col.GSD
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.L2.Col.GSD.Dua
variable {S S' : GSD K} (P : Dua S S') (σ : K →+* ℂ)

theorem Formalism.L2.Col.GSD.Dua.partner (h : S.Ok) (φ : S.EqFun) :
    ∃ ψ : S'.EqFun, ∀ (d : S.D) (x : S.V), P.B x ((ψ : S'.D → S'.V) (P.eD d)) = S.pair ((φ : S.D → S.V) d) x := by sorry
