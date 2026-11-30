-- Prove2me | Theorems.hex_fd.hex_d5.Thm_GlobalTheory_CompanionTheory_DomGLVal_open_shrink
-- name    : GlobalTheory.CompanionTheory.DomGLVal.open_shrink
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:14:11.252227+00:00
-- url     : https://prove2.me/theorems/fdd5500c-1827-5f09-8cc6-e28947d139fe
-- title:
--   Dom GLVal: open shrink
-- statement:
--   The Dom GLVal construction uses the open shrink property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantElementsGlValued.lean#L307-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantElementsGlValued.lean#L307-L323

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
open Filter Topology

theorem GlobalTheory.CompanionTheory.DomGLVal.open_shrink (U : Set (GL (Fin n) L)) (hU : IsOpen U) (h1 : (1 : GL (Fin n) L) ∈ U) :
    ∃ m : ℕ, ∀ g : GL (Fin n) L,
      (∀ a b, Valued.v ((g : Matrix (Fin n) (Fin n) L) a b - (1 : Matrix (Fin n) (Fin n) L) a b) ≤ cc ^ m) →
      (∀ a b, Valued.v (((g⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) a b -
        (1 : Matrix (Fin n) (Fin n) L) a b) ≤ cc ^ m) → g ∈ U := by sorry
