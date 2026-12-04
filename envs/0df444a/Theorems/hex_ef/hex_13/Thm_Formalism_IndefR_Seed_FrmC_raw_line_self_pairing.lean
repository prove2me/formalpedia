-- Prove2me | Theorems.hex_ef.hex_13.Thm_Formalism_IndefR_Seed_FrmC_raw_line_self_pairing
-- name    : Formalism.IndefR.Seed.FrmC.raw_line_self_pairing
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:25:44.767802+00:00
-- url     : https://prove2.me/theorems/ef13429d-0617-5a62-80c4-2d346fce1e80
-- title:
--   Frm C: raw line self pairing
-- statement:
--   The Frm C construction uses the raw line self pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L129-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L129-L133

import Definitions.hex_cb.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalisedAdaptedVectorZero
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg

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
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable (n a c : ℕ) (neg : Fin n → Bool) (hn : n = a + c) (hneg : ∀ x : Fin n, neg x = decide (a + c / 2 ≤ (x : ℕ)))
include hn hneg

theorem Formalism.IndefR.Seed.FrmC.raw_line_self_pairing (hc : c % 2 = 1) (pz : E) (T : ℕ) (hpz : star pz * pz = (T : E)) :
    Examples₂.diagForm n neg (rawZ n a c pz) (rawZ n a c pz) = -(T : E) := by sorry
