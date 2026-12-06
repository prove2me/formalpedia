-- Prove2me | Theorems.hex_fb.hex_49.Thm_GlobalTheory_RowReal_WeightsX_pairwise_listBlock
-- name    : GlobalTheory.RowReal.WeightsX.pairwise_listBlock
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:46:04.329114+00:00
-- url     : https://prove2.me/theorems/fb496e24-c023-51f8-85e2-72f0626dcd70
-- title:
--   Weights X: pairwise list Block
-- statement:
--   The Weights X construction uses the pairwise list Block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ChiGridHighestWeightEqCompactChainParameter.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ChiGridHighestWeightEqCompactChainParameter.lean#L18-L23

import Mathlib
import Definitions.hex_b5.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasurePreservingMulRight
import Definitions.hex_b0.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqBotOrTopOfTensor
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_a2.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChiGridHighestWeightEqCompactChainParameter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.ChiGrid GlobalTheory.RowReal
open Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory GlobalTheory.RowReal GlobalTheory.RowReal.WeightsX
open GlobalTheory.SignedHC

theorem GlobalTheory.RowReal.WeightsX.pairwise_listBlock (c : ℚ) (n : ℕ) : (GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries.block c n).Pairwise (· > ·) := by sorry
