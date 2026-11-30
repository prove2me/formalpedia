-- Prove2me | Theorems.hex_ff.hex_98.Thm_GlobalTheory_CompanionTheory_NormElem_DiagGL_comm
-- name    : GlobalTheory.CompanionTheory.NormElem.DiagGL.comm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:52:11.812278+00:00
-- url     : https://prove2.me/theorems/ff986fe2-796a-4559-9f33-f37b41d1c175
-- title:
--   Diag GL: comm
-- statement:
--   The Diag GL construction uses the comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriOrbitalComparison.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriOrbitalComparison.lean#L30-L36

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_08.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriOrbitalComparison
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Polynomial
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormElem
noncomputable section
variable {F : Type*} [Field F] {n : ℕ}

theorem GlobalTheory.CompanionTheory.NormElem.DiagGL.comm {g g' : GL (Fin n) F} (h : DiagGL g) (h' : DiagGL g') : g * g' = g' * g := by sorry
