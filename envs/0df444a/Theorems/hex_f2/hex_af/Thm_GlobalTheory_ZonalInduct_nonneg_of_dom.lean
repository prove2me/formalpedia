-- Prove2me | Theorems.hex_f2.hex_af.Thm_GlobalTheory_ZonalInduct_nonneg_of_dom
-- name    : GlobalTheory.ZonalInduct.nonneg_of_dom
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:12:58.614004+00:00
-- url     : https://prove2.me/theorems/f2af678c-c17a-5e9c-8441-379b62a775a7
-- title:
--   Zonal Induct: nonneg of dom
-- statement:
--   The Zonal Induct construction uses the nonneg of dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CartanDecompositionDominanceOrder.lean#L50-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CartanDecompositionDominanceOrder.lean#L50-L64

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_d4.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PosIffLtCard
import Definitions.hex_fa.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CartanDecompositionDominanceOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
noncomputable section
open GlobalTheory GlobalTheory.ZonalInduct

theorem GlobalTheory.ZonalInduct.nonneg_of_dom {N : ℕ} {ν e : Fin N → ℤ} (hν : Antitone ν) (he : ∀ i, 0 ≤ e i)
    (hle : ∀ j, psum ν j ≤ psum e j) (hsum : ∑ i, ν i = ∑ i, e i) (i : Fin N) : 0 ≤ ν i := by sorry
