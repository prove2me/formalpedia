-- Prove2me | Theorems.hex_f2.hex_e6.Thm_P2M_Formalism_MainNotions_GL3Columns_aux__atP_557297a2f0b5
-- name    : P2M_Formalism_MainNotions_GL3Columns_aux__atP_557297a2f0b5
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:51:07.94276+00:00
-- url     : https://prove2.me/theorems/f2e638ec-274e-50c9-b0aa-63caf63f23c9
-- title:
--   P2 M Formalism Main Notions GL3 Columns aux  at P 557297a2f0b5: P2 M Formalism Main Notions GL3 Columns aux  at P 557297a2f0b5
-- statement:
--   The P2 M Formalism Main Notions GL3 Columns aux  at P 557297a2f0b5 construction uses the P2 M Formalism Main Notions GL3 Columns aux  at P 557297a2f0b5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GL3Columns.lean#L1278-L1285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GL3Columns.lean#L1278-L1285

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_34.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_KerTiesI
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GL3Columns
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.StandardLatticesGL3
open Formalism.MainNotions.G

theorem P2M_Formalism_MainNotions_GL3Columns_aux__atP_557297a2f0b5 {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {e : FamE D} {Q : DtAd D} (hp : aux₃ D cc δ e Q)
    {Gt : GatTies D} {c : LatCmp D} {Tw : TwForms D}
    {u : D.what₂.Word} {w : D.what₂.places.Pl} [Fact (D.what₂.places.resChar w).Prime]
    {h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} {Fl : Fills (D.gat u w h)}
    {Lv : Levels Fl} {Ch : Chain Lv}
    (Kp : LocalToGlobal₂ D Gt c Tw u w h Ch) {O : LiftObj D (D.chTw u (D.what₂.muAt w))} (A : ∀ j, AdLift D cc δ e Q O j)
    (hr : ∀ j < D.R.m, RankOK D j) : kjAtP Kp A := by sorry

alias «Formalism».«MainNotions».«GL3Columns».«aux₃».«atP» := P2M_Formalism_MainNotions_GL3Columns_aux__atP_557297a2f0b5
