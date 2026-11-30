-- Prove2me | Theorems.hex_ed.hex_88.Thm_Annulus_band_hole_mass
-- name    : Annulus.band_hole_mass
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:09:40.282444+00:00
-- url     : https://prove2.me/theorems/ed88c671-f27f-5c45-ac90-0574d0618665
-- title:
--   Annulus: band hole mass
-- statement:
--   The carrier band of a maximal surviving candidate pair contains a definite amount of the
--   final hole.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Pruning.lean#L32-L60
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Pruning.lean#L32-L60

module
public import Definitions.hex_a8.hex_38.Def_PlanksLean_Overlap_Cone
public import Definitions.hex_60.hex_5e.Def_PlanksLean_Overlap_Needle
public import Definitions.hex_e3.hex_a1.Def_PlanksLean_Overlap_Select
public import Definitions.hex_c7.hex_d0.Def_PlanksLean_Overlap_DenseDisk
public import Definitions.hex_53.hex_d8.Def_PlanksLean_Overlap_Pruning
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]

theorem Annulus.band_hole_mass (P : ι → Plank) {w : ℝ} (hw0 : 0 < w) (hw : EqualWidth P w)
    (hsep : AngleSep P w) {S : Finset ι} {k l : ι} (hcand : IsCandidate P k l)
    (hnr : ¬ IsRemovable P k l)
    (hmax : ∀ m ∈ S, IsCandidate P k m →
      |inner ℝ (J (P k).n) (P m).n| ≤ |inner ℝ (J (P k).n) (P l).n|) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      carrierBand (P k) σ (7 / 100 * kRho * |inner ℝ (J (P k).n) (P l).n|) ⊆ ball 0 1 ∧
      ENNReal.ofReal (83 / 1000 * kRho ^ 2 * |inner ℝ (J (P k).n) (P l).n|) ≤
        volume (carrierBand (P k) σ (7 / 100 * kRho * |inner ℝ (J (P k).n) (P l).n|) ∩
          holeS P S) := by sorry
