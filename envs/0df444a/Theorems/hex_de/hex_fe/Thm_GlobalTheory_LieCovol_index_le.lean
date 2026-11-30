-- Prove2me | Theorems.hex_de.hex_fe.Thm_GlobalTheory_LieCovol_index_le
-- name    : GlobalTheory.LieCovol.index_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:37:51.498076+00:00
-- url     : https://prove2.me/theorems/defecdb7-9188-4fb3-9353-9511bfb0daa6
-- title:
--   Lie Covol: index le
-- statement:
--   The Lie Covol construction uses the index le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramUnipotentLieLatticeDomainVolumeBound.lean#L279-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramUnipotentLieLatticeDomainVolumeBound.lean#L279-L331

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

theorem GlobalTheory.LieCovol.index_le (K : Type) [Field K] [NumberField K] (R S : Type) [Fintype R] [Fintype S] [DecidableEq S]
    (A : Matrix S R (𝓞 K)) (D : Matrix S S (𝓞 K)) (hD : D.det ≠ 0) :
    ∃ H : AddSubgroup (R → 𝓞 K), (∀ x, x ∈ H ↔ ∃ z, A *ᵥ x + D *ᵥ z = 0) ∧ H.index ≠ 0 ∧
      (H.index : ℝ) ≤ ∏ w : InfinitePlace K, w (D.det : 𝓞 K) ^ w.mult := by sorry
