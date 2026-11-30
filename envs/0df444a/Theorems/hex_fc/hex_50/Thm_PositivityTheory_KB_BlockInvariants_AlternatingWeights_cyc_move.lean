-- Prove2me | Theorems.hex_fc.hex_50.Thm_PositivityTheory_KB_BlockInvariants_AlternatingWeights_cyc_move
-- name    : PositivityTheory.KB.BlockInvariants.AlternatingWeights.cyc_move
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:25:41.746133+00:00
-- url     : https://prove2.me/theorems/fc50f498-363f-58b3-af0d-e2f913241624
-- title:
--   Alternating Weights: cyc move
-- statement:
--   The Alternating Weights construction uses the cyc move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/Weights.lean#L69-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/Weights.lean#L69-L80

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_22.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_Weights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open scoped Kronecker
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
open PositivityTheory.KB.BlockInvariants.AlternatingWeights
variable {L : Type} [Field L] [NumberField L]

theorem PositivityTheory.KB.BlockInvariants.AlternatingWeights.cyc_move {N q : ℕ} (σ : Equiv.Perm (Fin q)) (X Z : Fin q → Matrix (Fin N) (Fin N) ℂ) :
    ∑ a : Fin q → Fin N, ∏ i, (X i * Z i) (a i) (a (σ i)) =
      ∑ a : Fin q → Fin N, ∏ i, (Z (σ⁻¹ i) * X i) (a i) (a (σ i)) := by sorry
