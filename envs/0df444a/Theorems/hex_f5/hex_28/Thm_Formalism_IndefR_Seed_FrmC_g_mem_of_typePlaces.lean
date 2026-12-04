-- Prove2me | Theorems.hex_f5.hex_28.Thm_Formalism_IndefR_Seed_FrmC_g_mem_of_typePlaces
-- name    : Formalism.IndefR.Seed.FrmC.g_mem_of_typePlaces
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:26:05.519039+00:00
-- url     : https://prove2.me/theorems/f5289c85-2a78-5173-b82d-9050afa5e3d0
-- title:
--   Frm C: g mem of type Places
-- statement:
--   The Frm C construction uses the g mem of type Places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L1012-L1031
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L1012-L1031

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

theorem Formalism.IndefR.Seed.FrmC.g_mem_of_typePlaces {D : D7} {pb : Fin 2 → 𝓞 D.host.E} {Pg : Finset (Pl D.host.E)}
    (h : Formalism.IndefR.Lev.IsTypePlaces (D := D) D.host.g pb Pg) :
    ∀ PP ∈ Pg, ((D.host.g 0 * D.host.g 1 : ℕ) : 𝓞 D.host.E) ∈ PP.asIdeal := by sorry
