-- Prove2me | Theorems.hex_ea.hex_df.Thm_GlobalTheory_CompanionTheory_IwGLV_low_fac
-- name    : GlobalTheory.CompanionTheory.IwGLV.low_fac
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:15:21.929353+00:00
-- url     : https://prove2.me/theorems/eadfb69d-ea1b-5800-a934-ef6f78acc405
-- title:
--   Iw GLV: low fac
-- statement:
--   The Iw GLV construction uses the low fac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriGlValuedDatum.lean#L351-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriGlValuedDatum.lean#L351-L358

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
variable {ϖ : L}
  (hϖ : Valued.v ϖ = ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)))
include hϖ

theorem GlobalTheory.CompanionTheory.IwGLV.low_fac {l : Matrix (Fin n) (Fin n) (OL L)} (hl : LowerUnip (piO hϖ) l) :
    ∃ U : GL (Fin n) (OL L), (U : Matrix (Fin n) (Fin n) (OL L)) = l ∧
      iO L n U ∈ IwGL L n ⊓ lowSub := by sorry
