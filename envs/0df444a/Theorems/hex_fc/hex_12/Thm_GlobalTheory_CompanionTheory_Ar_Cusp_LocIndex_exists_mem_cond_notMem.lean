-- Prove2me | Theorems.hex_fc.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocIndex_exists_mem_cond_notMem
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.LocIndex.exists_mem_cond_notMem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:14:04.049129+00:00
-- url     : https://prove2.me/theorems/fc12b4f6-c496-5742-adbd-c4b40ba08e74
-- title:
--   Loc Index: exists mem cond not Mem
-- statement:
--   The Loc Index construction uses the exists mem cond not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalIndexAtSinglePlace.lean#L56-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalIndexAtSinglePlace.lean#L56-L78

import Mathlib
import Definitions.hex_07.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlaceEqOneOfNotMem
import Definitions.hex_b7.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalIndexAtSinglePlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.LocIndex
variable {L : Type} [Field L] [NumberField L] {W : Type} [AddCommGroup W] [Module (𝓞 L) W]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.LocIndex.exists_mem_cond_notMem {A B : Submodule (𝓞 L) W} (w : FinitePlace L)
    (hloc : locAt w A = locAt w B)
    (hfin : B.toAddSubgroup.relIndex A.toAddSubgroup ≠ 0) :
    ∃ s ∈ cond A B, s ∉ w.maximalIdeal.asIdeal := by sorry
