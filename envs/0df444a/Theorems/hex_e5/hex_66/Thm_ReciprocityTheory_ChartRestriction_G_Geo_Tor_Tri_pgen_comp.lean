-- Prove2me | Theorems.hex_e5.hex_66.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pgen_comp
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Tri.pgen_comp
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T23:18:18.314256+00:00
-- url     : https://prove2.me/theorems/e5669515-349c-429c-a811-e47553e59ca0
-- title:
--   Tri: pgen comp
-- statement:
--   The Tri construction uses the pgen comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/PullCub.lean#L329-L339
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/PullCub.lean#L329-L339

import Definitions.hex_a9.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArcSt
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi
variable {X X' X'' : Scheme.{0}} {L : LB X} {L' : LB X'} {L'' : LB X''} {F : X' ⟶ X} {F' : X'' ⟶ X'}
variable {w : LB.Iso L' (L.pull F)} {w' : LB.Iso L'' (L'.pull F')} {w'' : LB.Iso L'' (L.pull (F' ≫ F))}

theorem ReciprocityTheory.ChartRestriction.G.Geo.Tor.Tri.pgen_comp (T : Tri w w' w'') (hL' : L'.IsLB) (hw : PGen w) (hw' : PGen w') : PGen w'' := by sorry
