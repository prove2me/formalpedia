-- Prove2me | Theorems.hex_fc.hex_e5.Thm_GlobalTheory_SepPer_losses_le
-- name    : GlobalTheory.SepPer.losses_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T21:05:42.193416+00:00
-- url     : https://prove2.me/theorems/fce5647b-6ae5-52aa-9b75-a6dfe905aadd
-- title:
--   Sep Per: losses le
-- statement:
--   The Sep Per construction uses the losses le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridDepthPaysEveryLoss.lean#L66-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridDepthPaysEveryLoss.lean#L66-L110

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound
import Definitions.hex_5b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridDepthPaysEveryLoss
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SepPer

theorem GlobalTheory.SepPer.losses_le {C CF f n m L lY P lN : ℝ} (hC : 0 ≤ C) (hCF : 6510 ≤ CF) (hf : 1 ≤ f) (hn : C + 1 ≤ n)
    (hm0 : 0 ≤ m) (hmn : m ≤ n) (hL : 1 ≤ L) (hlY : lY ≤ n ^ 3 + 21 * L)
    (hP : CF * f ^ 2 * n ^ 6 * L ≤ P) (hN : P < lN) :
    Real.log 2 + (C * f * n ^ 4 * L + (6 * n + 9) * f) +
      f * (Real.log 2 + m * (Real.log 2 + C * f * n ^ 4 * L + lY)) ≤ lN / 2 := by sorry
