-- Prove2me | Theorems.hex_e7.hex_e5.Thm_GlobalTheory_DualPairCompare_gen_smooth_comp
-- name    : GlobalTheory.DualPairCompare.gen_smooth_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:55:49.247478+00:00
-- url     : https://prove2.me/theorems/e7e5f5d4-bf4b-58e6-9a56-3f0f3ab41be6
-- title:
--   Dual Pair Compare: gen smooth comp
-- statement:
--   The Dual Pair Compare construction uses the gen smooth comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ContinuousOfIsTheta.lean#L39-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ContinuousOfIsTheta.lean#L39-L44

import Mathlib
import Definitions.hex_4e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CoordDnApply
import Definitions.hex_4b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContinuousOfIsTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open GlobalTheory GlobalTheory.DualPairCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.IndefiniteRowSideFullHecke
variable {M N : Type} [AddCommGroup M] [TopologicalSpace M] [AddCommGroup N] [TopologicalSpace N]

theorem GlobalTheory.DualPairCompare.gen_smooth_comp (φ : M →+ N) (hφ : Continuous φ) (Z : M → Prop) (Z' : N → Prop) (hZ : ∀ x, Z x → Z' (φ x))
    (f : N → ℂ) (h : SmoothAlong Z' f) : SmoothAlong Z (f ∘ φ) := by sorry
