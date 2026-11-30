-- Prove2me | Theorems.hex_de.hex_1b.Thm_GlobalTheory_LeviIso_RadLoc_exists_subset
-- name    : GlobalTheory.LeviIso.RadLoc.exists_subset
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:32:00.232139+00:00
-- url     : https://prove2.me/theorems/de1b7b44-2b56-55ba-9832-bf666d8aa3c4
-- title:
--   Rad Loc: exists subset
-- statement:
--   The Rad Loc construction uses the exists subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasEuclideanBallVolumeHaarComplexGLInverse.lean#L84-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasEuclideanBallVolumeHaarComplexGLInverse.lean#L84-L98

import Mathlib
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PoissonSummationInfinitePlaceGaussianLattice
import Definitions.hex_92.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasEuclideanBallVolumeHaarComplexGLInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.LeviIso
open Formalism.REAL (hs)
noncomputable section
open GlobalTheory GlobalTheory.LeviIso GlobalTheory.LeviIso.RadLoc

theorem GlobalTheory.LeviIso.RadLoc.exists_subset {j : ℕ} {P : (Fin j → Fin j → ℂ) → Prop}
    (h : ∀ᶠ x in nhds (Matrix.of.symm (1 : Matrix (Fin j) (Fin j) ℂ)), P x) :
    ∃ δ > 0, ∀ s, 0 ≤ s → s < δ → ∀ x ∈ unitBallAt j s, P x := by sorry
