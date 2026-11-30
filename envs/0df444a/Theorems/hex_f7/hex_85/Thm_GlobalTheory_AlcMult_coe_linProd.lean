-- Prove2me | Theorems.hex_f7.hex_85.Thm_GlobalTheory_AlcMult_coe_linProd
-- name    : GlobalTheory.AlcMult.coe_linProd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:13:45.911036+00:00
-- url     : https://prove2.me/theorems/f785e9af-e752-5f7f-9217-1fb38f777c10
-- title:
--   Alc Mult: coe lin Prod
-- statement:
--   The Alc Mult construction uses the coe lin Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ResidueMultisetEqOfShiftedSeriesEq.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ResidueMultisetEqOfShiftedSeriesEq.lean#L50-L53

import Mathlib
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodTopBot
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_35.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ResidueMultisetEqOfShiftedSeriesEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions GlobalTheory.Alc
open GlobalTheory GlobalTheory.AlcMult

theorem GlobalTheory.AlcMult.coe_linProd {k : Type} [Field k] {ι : Type} [Fintype ι] (a : ι → k) :
    ((linProd a : Polynomial k) : PowerSeries k) = ∏ i, (1 - PowerSeries.C (a i) * PowerSeries.X) := by sorry
