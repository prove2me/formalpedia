-- Prove2me | Theorems.hex_f0.hex_3d.Thm_QFTLocalOps_lemma_57
-- name    : QFTLocalOps.lemma_57
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:01.497605+00:00
-- url     : https://prove2.me/theorems/f03d19d1-c60a-5446-a1ce-74ba2d678f0c
-- title:
--   Lemma 57 — two-site genericity implies genericity
-- statement:
--   A two-site (null) generic QFT is (null) generic; moreover, for regular compacts $K_1,\dots,K_m$ the (null) generic tuples with respect to $(K_j)_j$ are dense in $C_0^\infty(K_1)\times\dots\times C_0^\infty(K_m)$.
--
--   Differences from the source:
--   - encoding: a time-oriented, oriented, smooth, paracompact, nonempty manifold with finitely many components, metric of signature (+,−,…,−), globally hyperbolic (no closed timelike curves, compact causal hulls of compacts) → `Spacetime E M`: Hausdorff manifold modelled on a finite-dimensional real inner product space `E`, the published `WallGSL.LorentzianMetric` (signature (−,+,…,+), time orientation by a continuous timelike vector field, causal relations by piecewise C¹ causal curves) plus these conditions; reason: the published Lorentzian-metric definition uses the opposite sign convention; g ↦ −g identifies the two classes of spacetimes
--   - encoding: density in C₀^∞(K_1) × … × C₀^∞(K_m) → sequential density for `TestTendsto` (convergence of all chart derivatives uniformly on compacts with supports in a fixed compact); reason: the test-function topology on C₀^∞(K) is metrizable, so closure equals sequential closure
-- source:
--   J. Mandrysch, R. Simmons, M. Navascués, Causality and realizability of local operations in quantum field theory, arXiv:2607.12976v2, p. 52, Lemma 57

import Mathlib
import Definitions.hex_aa.hex_ae.Def_WallGSL_Spacetime
import Definitions.hex_c5.hex_e8.Def_QFTLocalOps_Weyl
import Definitions.hex_59.hex_d1.Def_QFTLocalOps_Spacetime
import Definitions.hex_92.hex_c1.Def_QFTLocalOps_FreeField
import Definitions.hex_0e.hex_5f.Def_QFTLocalOps_Generic

open scoped Manifold Topology ContDiff
open Set Filter MeasureTheory

namespace QFTLocalOps

/-- arXiv:2607.12976v2, Lemma 57, p. 52. A two-site (null) generic QFT is (null) generic; moreover,
for every vector of regular compacts `K = (K_j)_{j=1}^m`, the set of (null) generic functions with
respect to `K` is dense in `C₀^∞(K_1) × … × C₀^∞(K_m)`. -/
theorem lemma_57 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [MeasurableSpace M] [BorelSpace M] {st : Spacetime E M} (Φ : FreeScalarQFT st) :
    (Φ.IsTwoSiteGeneric → Φ.IsGeneric ∧
      ∀ (m : ℕ) (K : Fin m → Set M), (∀ j, IsRegularCompact (K j)) →
        IsDenseInTestProduct E K {f | Φ.IsGenericFor K f}) ∧
    (Φ.IsTwoSiteNullGeneric → Φ.IsNullGeneric ∧
      ∀ (m : ℕ) (K : Fin m → Set M), (∀ j, IsRegularCompact (K j)) →
        IsDenseInTestProduct E K {f | Φ.IsNullGenericFor K f}) := by sorry

end QFTLocalOps
