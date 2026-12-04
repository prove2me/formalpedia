-- Prove2me | Theorems.hex_e6.hex_5e.Thm_GlobalTheory_CompanionTheory_CompactFix_finiteDimensional_ker_sub_id
-- name    : GlobalTheory.CompanionTheory.CompactFix.finiteDimensional_ker_sub_id
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:11:44.407577+00:00
-- url     : https://prove2.me/theorems/e65e8f04-7116-52d3-a209-7209b3f54503
-- title:
--   Compact Fix: finite Dimensional ker sub id
-- statement:
--   The Compact Fix construction uses the finite Dimensional ker sub id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDimensionalKerSubId.lean#L7-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDimensionalKerSubId.lean#L7-L42

import Mathlib
import Definitions.hex_4f.hex_79.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_CuspInvariantsFinite_CuspInvFin
import Definitions.hex_f3.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalKerSubId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CompactFix

theorem GlobalTheory.CompanionTheory.CompactFix.finiteDimensional_ker_sub_id {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) (hT : IsCompactOperator T) :
    FiniteDimensional ℂ (LinearMap.ker ((T : X →ₗ[ℂ] X) - LinearMap.id)) := by sorry
