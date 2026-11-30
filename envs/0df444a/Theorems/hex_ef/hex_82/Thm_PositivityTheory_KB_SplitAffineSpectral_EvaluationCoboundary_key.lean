-- Prove2me | Theorems.hex_ef.hex_82.Thm_PositivityTheory_KB_SplitAffineSpectral_EvaluationCoboundary_key
-- name    : PositivityTheory.KB.SplitAffineSpectral.EvaluationCoboundary.key
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:20:33.810393+00:00
-- url     : https://prove2.me/theorems/ef8238ab-2775-50e8-8466-87d7eefa771e
-- title:
--   Evaluation Coboundary: key
-- statement:
--   The Evaluation Coboundary construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/EvCob.lean#L17-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/EvCob.lean#L17-L35

import Definitions.hex_1a.hex_ca.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_InclInj
import Definitions.hex_72.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_EvCob
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SplitAffineSpectral
open PositivityTheory.KB.SplitAffineSpectral.EvaluationCoboundary
open PositivityTheory.KB

theorem PositivityTheory.KB.SplitAffineSpectral.EvaluationCoboundary.key {G : Type} [Group G] (j : ℕ) (e : (Fin (j + 1) → G) → ℝ) (he : Inv (MonoidHom.id G) e)
    (g : Fin (j + 1) → G) :
    dC e (fun i => (MonoidHom.id G) (Fin.partialProd g i) • (1 : G)) =
      ev (MonoidHom.id G) e 1 (bd G j (Finsupp.single g 1)) := by sorry
