-- Prove2me | Theorems.hex_dd.hex_61.Thm_GlobalTheory_NormalizationOpenImmersion_isOpenImmersion_toNormalization
-- name    : GlobalTheory.NormalizationOpenImmersion.isOpenImmersion_toNormalization
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:48:29.231265+00:00
-- url     : https://prove2.me/theorems/dd61cfe2-d8b8-5c80-a67b-999d497fb618
-- title:
--   Normalization Open Immersion: is Open Immersion to Normalization
-- statement:
--   The Normalization Open Immersion construction uses the is Open Immersion to Normalization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenImmersionToNormalization.lean#L7-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenImmersionToNormalization.lean#L7-L12

import Mathlib
import Definitions.hex_20.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionToNormalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open GlobalTheory GlobalTheory.NormalizationOpenImmersion

theorem GlobalTheory.NormalizationOpenImmersion.isOpenImmersion_toNormalization {V P X : Scheme.{0}} (c : V ⟶ P) (p : P ⟶ X) [IsSeparated p]
    (j : V ⟶ X) [IsOpenImmersion j] [inst : QuasiCompact c] [inst_1 : QuasiSeparated c]
    (h : c ≫ p = j) : IsOpenImmersion c.toNormalization := by sorry
