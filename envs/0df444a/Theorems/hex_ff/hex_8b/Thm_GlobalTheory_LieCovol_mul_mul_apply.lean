-- Prove2me | Theorems.hex_ff.hex_8b.Thm_GlobalTheory_LieCovol_mul_mul_apply
-- name    : GlobalTheory.LieCovol.mul_mul_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T10:40:06.608285+00:00
-- url     : https://prove2.me/theorems/ff8bbced-d3b6-5e5c-8278-1e3df7a53e0f
-- title:
--   Lie Covol: mul mul apply
-- statement:
--   The Lie Covol construction uses the mul mul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramUnipotentLieLatticeDomainVolumeBound.lean#L359-L367
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramUnipotentLieLatticeDomainVolumeBound.lean#L359-L367

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_84.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDual
import Definitions.hex_72.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentLieLatticeDomainVolumeBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV MeasureTheory
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.LieCovol
variable {K : Type} [Field K] {N : ℕ}

theorem GlobalTheory.LieCovol.mul_mul_apply (A x B : Matrix (Fin N) (Fin N) K) (T : Finset (Fin N × Fin N))
    (hx : ∀ i j, (i, j) ∉ T → x i j = 0) (a b : Fin N) :
    (A * x * B) a b = ∑ q ∈ T, A a q.1 * B q.2 b * x q.1 q.2 := by sorry
