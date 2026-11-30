-- Prove2me | Theorems.hex_ef.hex_e9.Thm_GlobalTheory_ProductChart_coords_sum
-- name    : GlobalTheory.ProductChart.coords_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:29:56.014701+00:00
-- url     : https://prove2.me/theorems/efe9046e-7661-4023-812b-5131cb2ffa26
-- title:
--   Product Chart: coords sum
-- statement:
--   The Product Chart construction uses the coords sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EventuallyBallSubset.lean#L198-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EventuallyBallSubset.lean#L198-L203

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormExpSubOneLeExpNorm
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrderedProductExpExpandingRealSmul
import Definitions.hex_17.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EventuallyBallSubset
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
open GlobalTheory
open GlobalTheory.ProductChart
open scoped Matrix.Norms.Frobenius
open GlobalTheory.NearUnitaryExp
variable {n : ℕ}

theorem GlobalTheory.ProductChart.coords_sum {N : ℕ} {E : Fin N → Matrix (Fin n) (Fin n) ℂ}
    (hE : ∀ i j, ip (E i) (E j) = if i = j then 1 else 0) (v : EuclideanSpace ℝ (Fin N)) :
    coords E (∑ i, v i • E i) = v := by sorry
