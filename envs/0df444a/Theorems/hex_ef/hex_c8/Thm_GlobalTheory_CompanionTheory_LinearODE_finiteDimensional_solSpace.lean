-- Prove2me | Theorems.hex_ef.hex_c8.Thm_GlobalTheory_CompanionTheory_LinearODE_finiteDimensional_solSpace
-- name    : GlobalTheory.CompanionTheory.LinearODE.finiteDimensional_solSpace
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:07:13.4497+00:00
-- url     : https://prove2.me/theorems/efc8445f-6a8d-5d68-bda3-837f44dda9da
-- title:
--   Linear ODE: finite Dimensional sol Space
-- statement:
--   The Linear ODE construction uses the finite Dimensional sol Space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LinearOdeValueDeterminedByShifts.lean#L110-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LinearOdeValueDeterminedByShifts.lean#L110-L119

import Mathlib
import Definitions.hex_4f.hex_79.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_CuspInvariantsFinite_CuspInvFin
import Definitions.hex_43.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearOdeValueDeterminedByShifts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LinearODE

theorem GlobalTheory.CompanionTheory.LinearODE.finiteDimensional_solSpace {p : Polynomial ℂ} (hp : p.Monic) :
    FiniteDimensional ℂ (solSpace p) := by sorry
