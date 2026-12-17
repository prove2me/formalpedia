-- Prove2me | Theorems.hex_e9.hex_57.Thm_GlobalTheory_LocFub_TopDens_dz_mul_sym
-- name    : GlobalTheory.LocFub.TopDens.dz_mul_sym
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:20:11.845577+00:00
-- url     : https://prove2.me/theorems/e957ba47-ce8e-5d94-a0aa-372bf075dc7b
-- title:
--   Top Dens: dz mul sym
-- statement:
--   The Top Dens construction uses the dz mul sym property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DensMulPullHeadL.lean#L71-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DensMulPullHeadL.lean#L71-L77

import Mathlib
import Definitions.hex_a4.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeadLApply
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_48.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReprEqZeroOfCardNe
import Definitions.hex_11.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensMulPullHeadL
import Theorems.hex_06.hex_c0.Thm_GlobalTheory_PrincipalIntegral_sym

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Set MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.CxForm GlobalTheory.LocFub
open GlobalTheory.GoodMetric (coordVec)
open GlobalTheory GlobalTheory.LocFub GlobalTheory.LocFub.TopDens

theorem GlobalTheory.LocFub.TopDens.dz_mul_sym {n : ℕ} (a : Fin n) : dz a * (sym (a, a) : Alt n) = 0 ∧ dzb a * (sym (a, a) : Alt n) = 0 := by sorry
