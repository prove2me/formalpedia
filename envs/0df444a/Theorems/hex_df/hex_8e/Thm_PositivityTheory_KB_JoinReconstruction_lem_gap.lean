-- Prove2me | Theorems.hex_df.hex_8e.Thm_PositivityTheory_KB_JoinReconstruction_lem_gap
-- name    : PositivityTheory.KB.JoinReconstruction.lem_gap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:26:17.191213+00:00
-- url     : https://prove2.me/theorems/df8e9146-c491-5fd7-b488-0eacd472df52
-- title:
--   Join Reconstruction: lem gap
-- statement:
--   The Join Reconstruction construction uses the lem gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/IteratedHeckeBounds/LemBound.lean#L37-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/IteratedHeckeBounds/LemBound.lean#L37-L48

import Definitions.hex_dd.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_Lemmas
import Definitions.hex_20.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_LemBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.JoinReconstruction
open PositivityTheory.KB
variable {L : Type} [Field L] [NumberField L] {N : ℕ}

theorem PositivityTheory.KB.JoinReconstruction.lem_gap (hGap : SGap) (hC : IsTotallyComplex L) (π : 𝓞 L) (hπ : Prime π)
    (hπ25 : 25 ≤ Ideal.absNorm (Ideal.span {π})) (h3N : 3 ≤ N) (d : Dom L N) (f : Gp L N → ℝ) (hf : Lz d f)
    (r : ℕ) : Lz d ((hecke (toK L N) (toP L N) (qel L N π hπ.ne_zero))^[r] f) ∧
      ∫ x in d.D, ((hecke (toK L N) (toP L N) (qel L N π hπ.ne_zero))^[r] f) (ofS L N x) ^ 2 ∂d.μ ≤
        ((3 / 5 : ℝ) ^ 2) ^ r * ∫ x in d.D, f (ofS L N x) ^ 2 ∂d.μ := by sorry
