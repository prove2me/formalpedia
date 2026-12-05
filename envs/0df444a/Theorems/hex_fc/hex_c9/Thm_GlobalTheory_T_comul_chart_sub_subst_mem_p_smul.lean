-- Prove2me | Theorems.hex_fc.hex_c9.Thm_GlobalTheory_T_comul_chart_sub_subst_mem_p_smul
-- name    : GlobalTheory.T.comul_chart_sub_subst_mem_p_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:24:27.486953+00:00
-- url     : https://prove2.me/theorems/fcc955d2-3777-5a80-b986-0603a1a99836
-- title:
--   T: comul chart sub subst mem p smul
-- statement:
--   The T construction uses the comul chart sub subst mem p smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComulChartSubSubstMemPSmulStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComulChartSubSubstMemPSmulStatement.lean#L12-L13

import Mathlib
import Definitions.hex_ac.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComulChartSubSubstMemPSmul
import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDer
import Definitions.hex_1a.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSubstEqZeroOfDegreeLt
import Definitions.hex_e4.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSubstRestrictSumVariables
import Definitions.hex_4c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComulChartSubSubstMemPSmulStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.LawDer
open TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.comul_chart_sub_subst_mem_p_smul : ∀ (p : ℕ) (O : Type) [CommRing O] (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d) (n : ℕ) (F : MvPowerSeries (Fin d) O), ∃ t : G.A n ⊗[O] G.A n, Coalgebra.comul (R := O) (c.ev n F) - c.ev₂ n (subst c.μ F) = (p : O) • t := by sorry
