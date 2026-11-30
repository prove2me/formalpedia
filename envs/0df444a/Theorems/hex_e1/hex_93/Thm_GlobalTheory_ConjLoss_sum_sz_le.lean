-- Prove2me | Theorems.hex_e1.hex_93.Thm_GlobalTheory_ConjLoss_sum_sz_le
-- name    : GlobalTheory.ConjLoss.sum_sz_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:33:08.304069+00:00
-- url     : https://prove2.me/theorems/e1932b78-4de7-5011-b854-7e9c7ea598bb
-- title:
--   Conj Loss: sum sz le
-- statement:
--   The Conj Loss construction uses the sum sz le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumPadicLogLe.lean#L26-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumPadicLogLe.lean#L26-L55

import Mathlib
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_c7.hex_57.Def_Formalism_QuotientMetricDivisors_SixthReductionExplicit
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e0.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OneLeLetterBlockLength
import Definitions.hex_12.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPadicLogLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
noncomputable section
open GlobalTheory GlobalTheory.ConjLoss

theorem GlobalTheory.ConjLoss.sum_sz_le (D : D7) (S : Finset D.what₂.places.Pl) (g : ℕ → ℝ) :
    ∑ w ∈ S, |SizeData₂.sz w (g (D.what₂.places.resChar w))| ≤
      ∑ p ∈ S.image D.what₂.places.resChar, 2 * (Real.log p * |g p|) := by sorry
