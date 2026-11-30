-- Prove2me | Theorems.hex_fd.hex_fb.Thm_GlobalTheory_FactorDepthProd_derivAt0_one_subst
-- name    : GlobalTheory.FactorDepthProd.derivAt0_one_subst
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:12:38.584157+00:00
-- url     : https://prove2.me/theorems/fdfbf308-bbcb-5705-b370-b8dbb9cda1f9
-- title:
--   Factor Depth Prod: deriv At0 one subst
-- statement:
--   The Factor Depth Prod construction uses the deriv At0 one subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetProductDepthInChartEqSumFactorDepths.lean#L23-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetProductDepthInChartEqSumFactorDepths.lean#L23-L32

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_ba.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsExpEqOfSubstLg
import Definitions.hex_f9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupOperatorDepthMulDisjointColumnsStatement
import Definitions.hex_a3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentialOperatorDepthRestrictColumnsStatement
import Definitions.hex_01.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetProductDepthInChartEqSumFactorDepths
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.FactorDepthProd
open MvPowerSeries ReciprocityTheory.PGsh GlobalTheory.FGDepth
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {κ : Type} [Fintype κ] {d : κ → ℕ}
  (G : ∀ b, LogFGL v (d b)) {ι : κ → Type} [∀ b, Fintype (ι b)] (u : ∀ b, ι b → Fin (d b) → C)

theorem GlobalTheory.FactorDepthProd.derivAt0_one_subst (f : MvPowerSeries (Σ b, Fin (d b)) C) :
    derivAt0 1 (subst (expAlong G u) f) = constantCoeff f := by sorry
