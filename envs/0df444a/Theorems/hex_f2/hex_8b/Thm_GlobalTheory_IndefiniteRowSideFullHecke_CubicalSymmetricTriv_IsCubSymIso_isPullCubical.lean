-- Prove2me | Theorems.hex_f2.hex_8b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CubicalSymmetricTriv_IsCubSymIso_isPullCubical
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.CubicalSymmetricTriv.IsCubSymIso.isPullCubical
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:12:35.736455+00:00
-- url     : https://prove2.me/theorems/f28bea54-edd7-5c69-bfc9-ec6800618e30
-- title:
--   Is Cub Sym Iso: is Pull Cubical
-- statement:
--   The Is Cub Sym Iso construction uses the is Pull Cubical property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/CMModuli/CubicalSymmetricTriv.lean#L81-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/CMModuli/CubicalSymmetricTriv.lean#L81-L83

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_CubicalSymmetricTriv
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
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.CubicalSymmetricTriv
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {S S' : Scheme.{0}} {G' : Over S'} {G : Over S} [GrpObj G'] [IsCommMonObj G']
  [GrpObj G] [IsCommMonObj G]

theorem GlobalTheory.IndefiniteRowSideFullHecke.CubicalSymmetricTriv.IsCubSymIso.isPullCubical {m : CubeMap G' G} {L' : CubSym G'} {L : CubSym G}
    {w : LB.Iso L'.L.L (L.L.L.pull m.F)} (h : IsCubSymIso m L' L w) :
    m.IsPullCubical L'.cub L.cub := by sorry
