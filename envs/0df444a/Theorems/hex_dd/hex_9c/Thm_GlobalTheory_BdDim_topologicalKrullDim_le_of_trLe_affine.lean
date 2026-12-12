-- Prove2me | Theorems.hex_dd.hex_9c.Thm_GlobalTheory_BdDim_topologicalKrullDim_le_of_trLe_affine
-- name    : GlobalTheory.BdDim.topologicalKrullDim_le_of_trLe_affine
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:56:58.952825+00:00
-- url     : https://prove2.me/theorems/dd9cc2e5-acc5-59c9-b3f4-224ca7b0e4dd
-- title:
--   Bd Dim: topological Krull Dim le of tr Le affine
-- statement:
--   The Bd Dim construction uses the topological Krull Dim le of tr Le affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DimClosedLeOfTranscendenceBound.lean#L61-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DimClosedLeOfTranscendenceBound.lean#L61-L75

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfRingHom
import Definitions.hex_80.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingKrullDimQuotientLeOfMinimalPrimes
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
import Definitions.hex_fd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimClosedLeOfTranscendenceBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.BdDim

theorem GlobalTheory.BdDim.topologicalKrullDim_le_of_trLe_affine {A : Type} [CommRing A] [Algebra.FiniteType ℤ A]
    {S : Set (PrimeSpectrum A)} (hS : IsClosed S) {n : ℕ} (h : ∀ y ∈ S, TrLe y.asIdeal.ResidueField n) :
    topologicalKrullDim S ≤ (n + 1 : ℕ) := by sorry
