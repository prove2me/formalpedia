-- Prove2me | Theorems.hex_ea.hex_23.Thm_GlobalTheory_NModHigh_modHigh_of_proj
-- name    : GlobalTheory.NModHigh.modHigh_of_proj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T17:38:55.473998+00:00
-- url     : https://prove2.me/theorems/ea236d89-af3b-4ca0-a6ef-bfc40b536706
-- title:
--   NMod High: mod High of proj
-- statement:
--   The NMod High construction uses the mod High of proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonodromyReductionModuloHighDegree.lean#L247-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonodromyReductionModuloHighDegree.lean#L247-L278

import Mathlib
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_a7.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilRingModHighDegreePropertyStatement
import Definitions.hex_47.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyReductionModuloHighDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NModHigh
open PowerSeries GlobalTheory.BK GlobalTheory.IndefiniteRowSideFullHecke.ImageStableDegreeBounds Matrix
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fact l.Prime]

theorem GlobalTheory.NModHigh.modHigh_of_proj {P : PhiMod O K l e a ι} {W : Submodule K (Vec K a ι)}
    (π : Vec K a ι →ₗ[K] Vec K a ι) (hπW : ∀ v, π v ∈ W) (hπ : ∀ v ∈ W, π v = v)
    (hL : ∀ v ∈ P.L, π v ∈ P.L) (hH : ∀ v ∈ MMHigh P, π v ∈ MMHigh P)
    (hu : ∀ i, ∀ v ∈ uL P i, π v ∈ uL P i) (hW : ∀ v ∈ W, P.conn v ∈ W) (h : ModHigh P ⊤) :
    ModHigh P W := by sorry
