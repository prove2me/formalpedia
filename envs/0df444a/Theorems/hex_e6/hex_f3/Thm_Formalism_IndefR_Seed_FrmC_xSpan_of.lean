-- Prove2me | Theorems.hex_e6.hex_f3.Thm_Formalism_IndefR_Seed_FrmC_xSpan_of
-- name    : Formalism.IndefR.Seed.FrmC.xSpan_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:25:58.829905+00:00
-- url     : https://prove2.me/theorems/e6f3fc95-9b04-598e-92ab-cd0f956595e0
-- title:
--   Frm C: x Span of
-- statement:
--   The Frm C construction uses the x Span of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L873-L892
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L873-L892

import Definitions.hex_cb.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalisedAdaptedVectorZero
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mi
open IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Seed Formalism.IndefR.Seed.FrmC
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.IndefR.Seed.FrmC.xSpan_of {D : D7} {pz lam : D.host.E} (hF : DiagonalEntries D pz lam) (j : ℕ) (hj : j < D.R.m) (sc : ℕ → D.host.E)
    (β : Matrix (Fin (D.sp.Y j).rank) (Fin (D.sp.Y j).rank) (EAf D)) (ei : AE D) (col : Fin (D.sp.Y j).rank)
    (hcol : (col : ℕ) < D.R.k ∨ D.R.k + (D.R.m - 1 - j) ≤ (col : ℕ))
    (hβ : ∀ r, toEAf D ei * β r col = toEAf D ei * eToEAf D (colN D.R.k (D.R.N j) (D.R.m - 1 - j) lam (star lam) sc pz col r)) :
    XSpanAt j β ei col := by sorry
