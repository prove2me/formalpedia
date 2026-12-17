-- Prove2me | Theorems.hex_fb.hex_46.Thm_GlobalTheory_CompanionTheory_ChernTwist_exists_poly_mInt
-- name    : GlobalTheory.CompanionTheory.ChernTwist.exists_poly_mInt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:02:31.903921+00:00
-- url     : https://prove2.me/theorems/fb4682a4-fb7e-54ec-86d3-484226c29bc1
-- title:
--   Chern Twist: exists poly m Int
-- statement:
--   The Chern Twist construction uses the exists poly m Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChernIntegralPolynomialGrowth.lean#L51-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChernIntegralPolynomialGrowth.lean#L51-L96

import Mathlib
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_f1.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsPresents_abafc9138d90d841
import Definitions.hex_ef.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralOfCombinedMetrics
import Definitions.hex_a0.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChernIntegralPolynomialGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.Published.ArDegreeModel
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChernTwist
variable {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

theorem GlobalTheory.CompanionTheory.ChernTwist.exists_poly_mInt (A : FinHolAtlas e X) (P Q : LocPot X) (hP : IsPotential A P) (hQ : IsPotential A Q)
    (g : X → ℝ) (hg : Continuous g) (S : Finset (Fin e)) :
    ∀ Φ : Fin e → LocPot X, (∀ i, IsPotential A (Φ i)) → ∃ R : Polynomial ℝ, R.natDegree ≤ S.card ∧
      ∀ t : ℝ, mInt A (fun i => if i ∈ S then P + Q.rsmul t else Φ i) g = R.eval t := by sorry
