-- Prove2me | Theorems.hex_e6.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_H1_primeLogSum_tail
-- name    : ReciprocityTheory.ChartRestriction.G.H1.primeLogSum_tail
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:45:12.199678+00:00
-- url     : https://prove2.me/theorems/e6030f89-a9b5-58d6-a01b-80f2550b36c4
-- title:
--   H1: prime Log Sum tail
-- statement:
--   The H1 construction uses the prime Log Sum tail property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FirstCohomology/PrimeLogSum.lean#L200-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FirstCohomology/PrimeLogSum.lean#L200-L227

import Definitions.hex_13.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ReducedBasisStatement
import Definitions.hex_25.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_PrimeLogSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.H1

theorem ReciprocityTheory.ChartRestriction.G.H1.primeLogSum_tail (N : ℕ) :
    ∑ n ∈ Finset.Icc 31 N, Real.log n / ((n : ℝ) * ((n : ℝ) - 1)) ≤
      (5 * Real.log 2 + 1) / 29 := by sorry
