-- Prove2me | Theorems.hex_ec.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_SCoF_core
-- name    : ReciprocityTheory.ChartRestriction.G.AR.Up.SCoF.core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:45:06.749393+00:00
-- url     : https://prove2.me/theorems/ec5c6e38-3207-5fe0-bed8-1fb5ff82aa06
-- title:
--   SCo F: core
-- statement:
--   The SCo F construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/SCoordStatementPfG.lean#L180-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/SCoordStatementPfG.lean#L180-L210

import Definitions.hex_a1.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPfD
import Definitions.hex_b2.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPfE
import Definitions.hex_02.hex_b8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPfF
import Definitions.hex_12.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPfG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.SCoF
open MvPolynomial Filter Topology
noncomputable section

theorem ReciprocityTheory.ChartRestriction.G.AR.Up.SCoF.core {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    {Fr : Type} [NormedAddCommGroup Fr] [NormedSpace ℂ Fr] {n N D : ℕ} (hD : n = D) (sg : K →+* ℂ)
    {dom Gen : Set Fr} (hdom : IsOpen dom) (hGs : Gen ⊆ dom) (hGd : dom ⊆ closure Gen)
    (pt : Fr → Ω →+* ℂ) (hpt : ∀ y ∈ Gen, (pt y).comp (algebraMap K Ω) = sg)
    (htr : Algebra.trdeg K Ω = D)
    (W : Fin (N + 1) → Fr → ℂ) (hW : ∀ j, DifferentiableOn ℂ (W j) dom)
    (u : Fin (N + 1) → Ω) (j0 : Fin (N + 1)) (hWu : ∀ y ∈ Gen, ∀ j, W j y = pt y (u j) * W j0 y)
    (c : EuclideanSpace ℂ (Fin n) → Fr) (hc : Differentiable ℂ c) {x : Fr} (hc0 : c 0 = x)
    (hx : x ∈ Gen) (hx0 : W j0 x ≠ 0) (jj : Fin n → Fin (N + 1))
    (hJ : (fderiv ℂ (fun z : EuclideanSpace ℂ (Fin n) => (WithLp.toLp 2 fun k =>
      W (jj k) (c z) / W j0 (c z) : EuclideanSpace ℂ (Fin n))) 0).det ≠ 0)
    (t : Fin (D + 1) × Fin (N + 1) → ℂ)
    (ht : ∀ Q : MvPolynomial (Fin (D + 1) × Fin (N + 1)) K, Q ≠ 0 → eval₂ sg t Q ≠ 0)
    (hs : ∀ i : Fin n, ∑ j, t ((Fin.cast hD i).succ, j) * W j x = 0)
    (hw : ∑ j, t (0, j) * W j x ≠ 0) :
    (fderiv ℂ (fun z : EuclideanSpace ℂ (Fin n) => (WithLp.toLp 2 fun i =>
      (∑ j, t ((Fin.cast hD i).succ, j) * W j (c z)) / (∑ j, t (0, j) * W j (c z)) :
        EuclideanSpace ℂ (Fin n))) 0).det ≠ 0 := by sorry
