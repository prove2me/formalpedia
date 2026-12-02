-- Prove2me | Theorems.hex_df.hex_3f.Thm_GlobalTheory_CompanionTheory_GeoTorus_evV_monomial
-- name    : GlobalTheory.CompanionTheory.GeoTorus.evV_monomial
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:10:13.855511+00:00
-- url     : https://prove2.me/theorems/df3f063a-aaf8-51da-9185-fd34b9d44395
-- title:
--   Geo Torus: ev V monomial
-- statement:
--   The Geo Torus construction uses the ev V monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorusMonomialEvalCompat.lean#L149-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorusMonomialEvalCompat.lean#L149-L191

import Mathlib
import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_7b.hex_25.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassGenus
import Definitions.hex_90.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusMonomialEvalCompat
import Theorems.hex_90.hex_35.Thm_CrystallineSemistableComparison_Pb_yS_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison.Pb
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GeoTorus
variable {K : Type} [Field K] {X : Scheme.{0}} {N : ℕ}

theorem GlobalTheory.CompanionTheory.GeoTorus.evV_monomial {d e : ℕ} (i : X ⟶ PSpace K N) (y : Fin (d + 1) → MvPolynomial (Fin (N + 1)) K)
    (hy : ∀ k, (y k).IsHomogeneous e) {V : X.Opens} (hV : V ≤ ⨅ k, i ⁻¹ᵁ Proj.basicOpen (grK K N) (y k))
    (S : Finset (Fin (d + 1))) (hS : V ≤ i ⁻¹ᵁ Proj.basicOpen (grK K N) (yS y S))
    (ht : ∀ k, IsUnit (tV i y hy V hV k)) {j : ℕ} (α : Fin (d + 1) → ℕ) (hα : ∑ k, α k = j * S.card)
    (h : ∏ k, y k ^ α k ∈ grK K N (j • (S.card * e))) :
    evV i (yS y S) V hS (HomogeneousLocalization.Away.mk (grK K N) (yS_mem y hy S) j (∏ k, y k ^ α k) h) =
      tpow (fun k => (ht k).unit) (fun k : Fin d => (α k.succ : ℤ) - (bS S j k.succ : ℤ)) := by sorry
