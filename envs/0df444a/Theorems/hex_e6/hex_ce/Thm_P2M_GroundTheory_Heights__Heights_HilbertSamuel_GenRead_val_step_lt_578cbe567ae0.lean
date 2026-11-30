-- Prove2me | Theorems.hex_e6.hex_ce.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_val_step_lt_578cbe567ae0
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_val_step_lt_578cbe567ae0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:38:03.098212+00:00
-- url     : https://prove2.me/theorems/e6ce7cc5-45c4-51c0-ac49-613fcb4f6803
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read val step lt 578cbe567ae0: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read val step lt 578cbe567ae0
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read val step lt 578cbe567ae0 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read val step lt 578cbe567ae0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftSpreadRead.lean#L334-L381
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftSpreadRead.lean#L334-L381

import Mathlib
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_b4.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKodairaGeneric
import Definitions.hex_7b.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftSpreadRead
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenRead
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] [CharZero Ω] (y : (Σ k, ι k) → Ω)
variable {y}
variable [LinearOrder K] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_val_step_lt_578cbe567ae0 (z : KH.CechC ℚ ι (MRingOver ℚ ι ⧸ KH.genIdeal y) 0)
    (hz : KH.cechD ℚ ι (MRingOver ℚ ι ⧸ KH.genIdeal y) 0 z = 0) {c d : ∀ k, ι k}
    (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (hd : ∀ k, y ⟨k, d k⟩ ≠ 0) (k0 : K) (hcd : ∀ k ≠ k0, c k = d k)
    (hlt : c k0 < d k0) : val y z (chartCell c) = val y z (chartCell d) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenRead».«val_step_lt» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_val_step_lt_578cbe567ae0
