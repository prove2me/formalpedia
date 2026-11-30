-- Prove2me | Theorems.hex_dd.hex_d3.Thm_GlobalTheory_CompanionTheory_DomGLVal_lower_facts
-- name    : GlobalTheory.CompanionTheory.DomGLVal.lower_facts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:14:03.330051+00:00
-- url     : https://prove2.me/theorems/ddd330eb-847c-5e3e-8a84-7a5cdd888c3e
-- title:
--   Dom GLVal: lower facts
-- statement:
--   The Dom GLVal construction uses the lower facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantElementsGlValued.lean#L336-L339
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantElementsGlValued.lean#L336-L339

import Mathlib
import Definitions.hex_17.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_CasselmanStrictlyDominantExample
import Definitions.hex_42.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantElementsGlValued
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DomGLVal
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
variable (D : CassData (GL (Fin n) L))

theorem GlobalTheory.CompanionTheory.DomGLVal.lower_facts (hJ : D.J = IwGL L n) (hNm : ∀ g, g ∈ D.Nm ↔ IsLowUniM g) {x : GL (Fin n) L}
    (hx : x ∈ D.J ⊓ D.Nm) : IsLowUniM x ∧ IsLowUniM x⁻¹ ∧ Integ x ∧ Integ x⁻¹ := by sorry
