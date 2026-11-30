-- Prove2me | Theorems.hex_e1.hex_3c.Thm_GlobalTheory_nonzeroLocus_secOfFinPow
-- name    : GlobalTheory.nonzeroLocus_secOfFinPow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:41:11.982002+00:00
-- url     : https://prove2.me/theorems/e13c25ef-ff93-5954-94f7-1749d1620809
-- title:
--   Global Theory: nonzero Locus sec Of Fin Pow
-- statement:
--   The Global Theory construction uses the nonzero Locus sec Of Fin Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemNonzeroLocusIffPowFn.lean#L421-L423
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemNonzeroLocusIffPowFn.lean#L421-L423

import Mathlib
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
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
variable {X Y Y' Z : Scheme.{0}}
variable {L : LB X} {m n : ℕ}

theorem GlobalTheory.nonzeroLocus_secOfFinPow {f : Y ⟶ X} (hn : 1 ≤ n)
    (s : (LB.LinComb L (K := Fin n) (fun _ => f) (fun _ => 1)).Sec) :
    nonzeroLocus (secOfFinPow s) = nonzeroLocus s := by sorry
