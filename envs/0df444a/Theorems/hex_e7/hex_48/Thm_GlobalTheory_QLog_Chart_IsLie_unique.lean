-- Prove2me | Theorems.hex_e7.hex_48.Thm_GlobalTheory_QLog_Chart_IsLie_unique
-- name    : GlobalTheory.QLog.Chart.IsLie.unique
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:01:29.029658+00:00
-- url     : https://prove2.me/theorems/e748455b-5f4b-51c9-9624-df1c0b064526
-- title:
--   Is Lie: unique
-- statement:
--   The Is Lie construction uses the unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/EqZeroOfForallPowDvd.lean#L263-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/EqZeroOfForallPowDvd.lean#L263-L273

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Theorems.hex_2d.hex_f1.Thm_GlobalTheory_MemLoc_CrisUnique_unique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries TensorProduct
open GlobalTheory GlobalTheory.QLog
open GlobalTheory.Katz GlobalTheory.PDivGroup GlobalTheory.Sandwich
open GlobalTheory.QLog.Chart
variable {p : ℕ} {O B Q : Type} [CommRing O] [CommRing B] [CommRing Q] {G : PDivGroup p O} {d : ℕ}
  (c : _root_.GlobalTheory.QLog.Chart G d)
variable {c}

theorem GlobalTheory.QLog.Chart.IsLie.unique [Algebra O Q] [IsHausdorff (Ideal.span {(p : O)}) O]
    {f : MvPowerSeries (Fin d) Q} {l l' : G.dual.Lie} (h1 : c.IsLie f l) (h2 : c.IsLie f l') :
    l = l' := by sorry
