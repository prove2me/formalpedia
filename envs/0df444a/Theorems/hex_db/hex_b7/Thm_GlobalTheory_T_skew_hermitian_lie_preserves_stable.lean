-- Prove2me | Theorems.hex_db.hex_b7.Thm_GlobalTheory_T_skew_hermitian_lie_preserves_stable
-- name    : GlobalTheory.T.skew_hermitian_lie_preserves_stable
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T17:53:54.192428+00:00
-- url     : https://prove2.me/theorems/dbb7c997-75ad-53f9-8cc1-9d6850c170db
-- title:
--   T: skew hermitian lie preserves stable
-- statement:
--   The T construction uses the skew hermitian lie preserves stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SkewHermitianLiePreservesStableStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SkewHermitianLiePreservesStableStatement.lean#L7-L8

import Mathlib
import Definitions.hex_b5.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SkewHermitianLiePreservesStable
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_fe.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SkewHermitianLiePreservesStableStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.skew_hermitian_lie_preserves_stable : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (F : Submodule ℂ (Sm E a)), FiniteDimensional ℂ F → (∀ k, ∀ φ ∈ F, cptRep E a k φ ∈ F) → ∀ X : GlobalTheory.CuspRep.Lie E a, (Matrix.of X)ᴴ = -(Matrix.of X) → ∀ φ ∈ F, lie E a X φ ∈ F := by sorry
