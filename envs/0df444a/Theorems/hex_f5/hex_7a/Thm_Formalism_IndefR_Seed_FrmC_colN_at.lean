-- Prove2me | Theorems.hex_f5.hex_7a.Thm_Formalism_IndefR_Seed_FrmC_colN_at
-- name    : Formalism.IndefR.Seed.FrmC.colN_at
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:25:58.609261+00:00
-- url     : https://prove2.me/theorems/f57a3380-8aa1-5f4f-b4fc-1d840a129ff8
-- title:
--   Frm C: col N at
-- statement:
--   The Frm C construction uses the col N at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L856-L860
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L856-L860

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

theorem Formalism.IndefR.Seed.FrmC.colN_at {D : D7} {pz lam : D.host.E} (Pg : Finset (Pl D.host.E)) (j : ℕ) (PP : Pl D.host.E) (i : ℕ)
    (hi : i < D.R.m - 1 - j) (r : ℕ) :
    colN D.R.k (D.R.N j) (D.R.m - 1 - j) lam (star lam) (scAt D Pg j PP) pz (D.R.k + i) r =
      scAt D Pg j PP i * adaptedVectorOnIndices (D.R.N j) (D.R.m - 1 - j) lam (star lam) pz i r := by sorry
