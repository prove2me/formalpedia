-- Prove2me | Theorems.hex_f1.hex_64.Thm_GlobalTheory_T_cuspidalSubspace_closed_rightTranslation_stable
-- name    : GlobalTheory.T.cuspidalSubspace_closed_rightTranslation_stable
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:25:30.072165+00:00
-- url     : https://prove2.me/theorems/f1640b1a-e9df-5c59-b327-da498cfc5598
-- title:
--   T: cuspidal Subspace closed right Translation stable
-- statement:
--   The T construction uses the cuspidal Subspace closed right Translation stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CuspidalSubspaceClosedRightTranslationStableStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CuspidalSubspaceClosedRightTranslationStableStatement.lean#L8-L9

import Mathlib
import Definitions.hex_0d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CuspidalSubspaceClosedRightTranslationStable
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_52.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CuspidalSubspaceClosedRightTranslationStableStatement
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cuspidalSubspace_closed_rightTranslation_stable : ∀ B : RowsAut, ∃ S : Submodule ℂ (B.I.L2 B.μf B.fund), (∀ F, F ∈ S ↔ B.I.IsCuspFn (B.I.muA B.μf) (B.I.ext F)) ∧ IsClosed (S : Set (B.I.L2 B.μf B.fund)) ∧ (∀ g, ∀ F ∈ S, B.R g F ∈ S) ∧ ∀ (F : B.I.L2 B.μf B.fund) (f : B.I.GA → ℂ), (∀ γ ∈ B.I.GFset, ∀ y, f (γ * y) = f y) → Continuous f → f =ᵐ[B.I.muA B.μf] B.I.ext F → (F ∈ S ↔ B.I.IsCuspFn (B.I.muA B.μf) f) := by sorry
