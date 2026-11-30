-- Prove2me | Theorems.hex_f8.hex_41.Thm_GlobalTheory_DualPairCompare_gen_smooth_equiv
-- name    : GlobalTheory.DualPairCompare.gen_smooth_equiv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:26:58.808719+00:00
-- url     : https://prove2.me/theorems/f8419e05-609d-576f-a1ae-f2ebd1dbc8b4
-- title:
--   Dual Pair Compare: gen smooth equiv
-- statement:
--   The Dual Pair Compare construction uses the gen smooth equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ContinuousOfIsTheta.lean#L46-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ContinuousOfIsTheta.lean#L46-L52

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

theorem GlobalTheory.DualPairCompare.gen_smooth_equiv (φ : M ≃+ N) (h1 : Continuous φ) (h2 : Continuous φ.symm) (Z : M → Prop) (Z' : N → Prop)
    (hZ : ∀ x, Z' (φ x) ↔ Z x) (f : N → ℂ) : SmoothAlong Z' f ↔ SmoothAlong Z (f ∘ φ) := by sorry
