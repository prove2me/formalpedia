-- Prove2me | Theorems.hex_ed.hex_5e.Thm_Formalism_IndefR_Seed_FrmC_mem_colN
-- name    : Formalism.IndefR.Seed.FrmC.mem_colN
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:25:31.581973+00:00
-- url     : https://prove2.me/theorems/ed5ef0ae-2871-5271-8b53-0a0b43fed1ed
-- title:
--   Frm C: mem col N
-- statement:
--   The Frm C construction uses the mem col N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L539-L551
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L539-L551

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
variable {E : Type} [Field E] [NumberField E]
variable (O : Subring E) (n k a c : ℕ) (l1 l2 : E) (sc : ℕ → E) (pz : E)

theorem Formalism.IndefR.Seed.FrmC.mem_colN (hl1 : l1 ∈ O) (hl2 : l2 ∈ O) (hpz : pz ∈ O) (hsc : ∀ i, sc i ∈ O) (cc r : ℕ) :
    colN k a c l1 l2 sc pz cc r ∈ O := by sorry
