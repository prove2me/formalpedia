-- Prove2me | Theorems.hex_ee.hex_08.Thm_GlobalTheory_DualPairCompare_gen_cont
-- name    : GlobalTheory.DualPairCompare.gen_cont
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:55:39.295063+00:00
-- url     : https://prove2.me/theorems/ee08b105-d3ac-5880-b809-5c5f20577b15
-- title:
--   Dual Pair Compare: gen cont
-- statement:
--   The Dual Pair Compare construction uses the gen cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/StdCharIffInt.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/StdCharIffInt.lean#L38-L40

import Mathlib
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_5c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_StdCharIffInt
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
variable {R : Type} [CommRing R] {a b : ℕ}

theorem GlobalTheory.DualPairCompare.gen_cont [TopologicalSpace R] [IsTopologicalRing R] (J Ji : Matrix (Fin a) (Fin a) R) (h1 : Ji * J = 1) :
    Continuous (leftMul (b := b) J Ji h1) ∧ Continuous (leftMul (b := b) J Ji h1).symm := by sorry
