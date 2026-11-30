-- Prove2me | Theorems.hex_e9.hex_d2.Thm_GlobalTheory_exists_sec_nonzeroLocus_eq_basicOpen
-- name    : GlobalTheory.exists_sec_nonzeroLocus_eq_basicOpen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:31:20.91629+00:00
-- url     : https://prove2.me/theorems/e9d29460-dfa1-4898-8f7d-d3b303e23723
-- title:
--   Global Theory: exists sec nonzero Locus eq basic Open
-- statement:
--   The Global Theory construction uses the exists sec nonzero Locus eq basic Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/ExistsSecNonzeroLocusEqBasicOpen.lean#L214-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/ExistsSecNonzeroLocusEqBasicOpen.lean#L214-L237

import Mathlib
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open LBGerm
variable {X : Scheme.{0}}
variable {L : LB X} {m n : ℕ}

theorem GlobalTheory.exists_sec_nonzeroLocus_eq_basicOpen [CompactSpace X] [QuasiSeparatedSpace X] (hL : L.IsLB) (r : Γ(X, ⊤))
    (i : L.ι) (hr : X.basicOpen r ≤ L.U i) : ∃ u : L.Sec, nonzeroLocus u = X.basicOpen r := by sorry
