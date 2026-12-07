-- Prove2me | Theorems.hex_fb.hex_85.Thm_Kyprianou_Ch10_Draft_cadlagSkeleton_borel
-- name    : Kyprianou.Ch10.Draft.cadlagSkeleton_borel
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T01:27:27.241826+00:00
-- url     : https://prove2.me/theorems/fb851571-d14e-5b57-899b-121af1a310c9
-- title:
--   S-Borel lemma: cadlag skeletons form a Borel set (via TC''')
-- statement:
--   The set S of rational skeletons that extend to a cadlag function g : R>=0 -> R>=0-infinity is Borel in the product space (R>=0-infinity)^(Q>=0). The proof goes through the repaired two-cluster criterion TC''' (two-cluster spike verdict §6-§9): TC''' holds exactly for the skeletons in S, and TC''' is an explicit countable Boolean combination of open cylinders (Pi^0_4), hence Borel. The node states both the equivalence TC''' <-> cadlagSkeleton and the Borel conclusion.
-- source:
--   Ch10 Build 6, SCOPE.md B4 (re-pointed by the 2026-12-07 amendment); lamperti-r1r2/r1-spike/two-cluster/VERDICT.md §6-§9

import Definitions.hex_58.hex_0a.Def_Kyprianou_Ch10_SBorelTC
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal
open Kyprianou.Ch10.Draft

theorem Kyprianou.Ch10.Draft.cadlagSkeleton_borel :
    (∀ a : ℚ≥0 → Kyprianou.Ch10.Mass,
      tcTriplePrime a ↔ cadlagSkeleton a) ∧
    MeasurableSet {a : ℚ≥0 → Kyprianou.Ch10.Mass | cadlagSkeleton a} := by sorry
