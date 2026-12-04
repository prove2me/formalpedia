-- Prove2me | Theorems.hex_f0.hex_d3.Thm_GlobalTheory_CompanionTheory_AvgFree_Ord_detect_of_idem
-- name    : GlobalTheory.CompanionTheory.AvgFree.Ord.detect_of_idem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:59:38.478646+00:00
-- url     : https://prove2.me/theorems/f0d3e281-810c-5275-8131-9e54d4464a70
-- title:
--   Ord: detect of idem
-- statement:
--   The Ord construction uses the detect of idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralOrderDataExistAtPlace.lean#L17-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralOrderDataExistAtPlace.lean#L17-L84

import Mathlib
import Definitions.hex_58.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EMatMulNegCol
import Definitions.hex_82.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FibreMassEq
import Definitions.hex_71.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntegralClosureCompletedCMAlgebraCompactOpen
import Definitions.hex_2a.hex_d2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_DictionaryStatement
import Definitions.hex_2f.hex_76.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_SpectralNormIntegrality_SpecInt
import Definitions.hex_1e.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralOrderDataExistAtPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AvgFree GlobalTheory.CompanionTheory.AvgFree.Ord
open MeasureTheory Filter Topology
open scoped ENNReal NNReal

theorem GlobalTheory.CompanionTheory.AvgFree.Ord.detect_of_idem {K : Type} [CommRing K] (O : Subring K) (I : Finset K)
    (hid : ∀ e ∈ I, e * e = e)
    (hdom : ∀ e ∈ I, ∀ x y : K, (e * x) * (e * y) = 0 → e * x = 0 ∨ e * y = 0)
    (htot : ∀ e ∈ I, ∀ x y : K, ∃ z ∈ O, e * x = z * (e * y) ∨ e * y = z * (e * x))
    (hsep : ∀ x : K, (∀ e ∈ I, e * x = 0) → x = 0)
    (n M : ℕ) (X : Fin n → Fin M → K) (hX : ¬ LinearIndependent K X) :
    ∃ e ∈ I, ∃ (l : Fin n) (a : Fin n → K), (∀ i, a i ∈ O) ∧ a l = 1 ∧
      ∀ k, e * ∑ i, X i k * a i = 0 := by sorry
