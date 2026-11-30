-- Prove2me | Theorems.hex_db.hex_f9.Thm_GlobalTheory_CompanionTheory_IwGLV_mem_IwGL_iff_pres
-- name    : GlobalTheory.CompanionTheory.IwGLV.mem_IwGL_iff_pres
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:03:35.624945+00:00
-- url     : https://prove2.me/theorems/dbf95046-584a-5800-9a28-75ff17ea662d
-- title:
--   Iw GLV: mem Iw GL iff pres
-- statement:
--   The Iw GLV construction uses the mem Iw GL iff pres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriGlValuedDatum.lean#L195-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriGlValuedDatum.lean#L195-L198

import Mathlib
import Definitions.hex_17.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_CasselmanStrictlyDominantExample
import Definitions.hex_d5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdInvOfBlockTriangular
import Definitions.hex_0f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlValuedDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct GlobalTheory.IwahoriFactor
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwGLV
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}

theorem GlobalTheory.CompanionTheory.IwGLV.mem_IwGL_iff_pres {g : GL (Fin n) L} : g ∈ IwGL L n ↔
    ∀ k : Fin (n + 1), ∀ x, (g : Matrix (Fin n) (Fin n) L) *ᵥ x ∈ latK L n k ↔ x ∈ latK L n k := by sorry
