-- Prove2me | Theorems.hex_e3.hex_1d.Thm_GlobalTheory_GamMul_Cong_uni_val
-- name    : GlobalTheory.GamMul.Cong.uni_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:13:56.190553+00:00
-- url     : https://prove2.me/theorems/e31ddae9-a317-40d3-8b28-20d60b624b6c
-- title:
--   Cong: uni val
-- statement:
--   The Cong construction uses the uni val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmallOpenCompactNormal.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmallOpenCompactNormal.lean#L24-L30

import Mathlib
import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_dd.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixIntegralIntegrableLinear
import Definitions.hex_62.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmallOpenCompactNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix MeasureTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.GamMul DiscreteGroups.sglob.LConv
noncomputable section
open GlobalTheory GlobalTheory.GamMul GlobalTheory.GamMul.Cong
variable {R : Type} [CommRing R] {m m₁ m₂ : ℕ}

theorem GlobalTheory.GamMul.Cong.uni_val (y : Matrix (Fin m₁) (Fin m₂) R) :
    (uni m 0 m₁ y).val = 1 + put m 0 m₁ y ∧ ((uni m 0 m₁ y)⁻¹).val = 1 - put m 0 m₁ y := by sorry
