-- Prove2me | Theorems.hex_de.hex_d8.Thm_GlobalTheory_CompanionTheory_CompIsoProof_continuous_glOf
-- name    : GlobalTheory.CompanionTheory.CompIsoProof.continuous_glOf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:37:14.833333+00:00
-- url     : https://prove2.me/theorems/ded8c8af-813f-54f2-816f-12b35f060108
-- title:
--   Comp Iso Proof: continuous gl Of
-- statement:
--   The Comp Iso Proof construction uses the continuous gl Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousCoordinate.lean#L46-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousCoordinate.lean#L46-L52

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_5e.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousCoordinate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CompIsoProof
variable {E : Type} [Field E] {a : ℕ}

theorem GlobalTheory.CompanionTheory.CompIsoProof.continuous_glOf : Continuous (glOf : (InfinitePlace E → GL (Fin a) ℂ) → GL (Fin a) (Cinf E)) := by sorry
