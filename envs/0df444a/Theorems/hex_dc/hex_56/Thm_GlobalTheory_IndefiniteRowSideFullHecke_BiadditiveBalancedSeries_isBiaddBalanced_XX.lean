-- Prove2me | Theorems.hex_dc.hex_56.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BiadditiveBalancedSeries_isBiaddBalanced_XX
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.BiadditiveBalancedSeries.isBiaddBalanced_XX
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:11:24.393509+00:00
-- url     : https://prove2.me/theorems/dc56cdb6-c089-4f84-b02b-2b7995fdd5cc
-- title:
--   Biadditive Balanced Series: is Biadd Balanced XX
-- statement:
--   The Biadditive Balanced Series construction uses the is Biadd Balanced XX property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/BiadditiveBalancedSeries.lean#L108-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/BiadditiveBalancedSeries.lean#L108-L133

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.BiadditiveBalancedSeries.isBiaddBalanced_XX (ty : Fin d → (O →+* k)) (i j : Fin d)
    (hij : ∀ a, ty i a = ty j (star a)) :
    IsBiaddBalanced (FB.triv (addLaw k d) (diagOAct ty)) k
      (X ((0 : Fin 2), i) * X ((1 : Fin 2), j)) := by sorry
