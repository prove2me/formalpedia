-- Prove2me | Theorems.hex_f9.hex_58.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BiadditiveBalancedSeries_ev_XX
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.BiadditiveBalancedSeries.ev_XX
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:17:13.233789+00:00
-- url     : https://prove2.me/theorems/f958b8d1-774f-484d-93ed-f687f4f10709
-- title:
--   Biadditive Balanced Series: ev XX
-- statement:
--   The Biadditive Balanced Series construction uses the ev XX property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/BiadditiveBalancedSeries.lean#L56-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/BiadditiveBalancedSeries.lean#L56-L62

import Mathlib
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_21.hex_f5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasSubstEv
import Definitions.hex_95.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BiadditiveBalancedSeries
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
open MvPowerSeries NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BiadditiveBalancedSeries
variable {O : Type} [CommRing O] [StarRing O] {k : Type} [Field k] [CharZero k] {d n : ℕ}
omit [CharZero k]

theorem GlobalTheory.IndefiniteRowSideFullHecke.BiadditiveBalancedSeries.ev_XX (a b : Pt k n d) (ha : ∀ i, constantCoeff (a i) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0) (i j : Fin d) :
    ev ![a, b] (X ((0 : Fin 2), i) * X ((1 : Fin 2), j) : PS k 2 d) = a i * b j := by sorry
