-- Prove2me | Theorems.hex_dc.hex_76.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_Comm_mulBy_apply
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.Comm.mulBy_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:14:04.285815+00:00
-- url     : https://prove2.me/theorems/dc763eed-de31-5ada-88f5-bee36173a9a0
-- title:
--   Comm: mul By apply
-- statement:
--   The Comm construction uses the mul By apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GluedLatticeFiniteIndex.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GluedLatticeFiniteIndex.lean#L12-L13

import Mathlib
import Definitions.hex_07.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlaceEqOneOfNotMem
import Definitions.hex_10.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GluedLatticeFiniteIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.Comm
variable {L : Type} [Field L] [NumberField L] {n : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.Comm.mulBy_apply (b : 𝓞 L) (x : Fin n → L) (i : Fin n) : mulBy b x i = (b : L) * x i := by sorry
