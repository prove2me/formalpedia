-- Prove2me | Theorems.hex_e6.hex_73.Thm_UnitaryProducts_Prose_walkLogIntegral_contDiffOn_two
-- name    : UnitaryProducts.Prose.walkLogIntegral_contDiffOn_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:32:15.37642+00:00
-- url     : https://prove2.me/theorems/e673878f-664c-571a-9fdd-e4b3a08794d2
-- title:
--   Prose: walk Log Integral cont Diff On two
-- statement:
--   Lemma A.2(ii): differentiating under the compact resolvent integral twice
--   produces continuous first and second derivatives and a `C²` integral on a closed
--   interval. The formulas use derivatives within the interval at both endpoints.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/WalkLogLocal.lean#L238-L270
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/WalkLogLocal.lean#L238-L270

module
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Topology.MetricSpace.Thickening
public import Definitions.hex_09.hex_97.Def_UnitaryProducts_Prose_WalkLogLocal
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator Pointwise
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.walkLogIntegral_contDiffOn_two {V D E : ℝ → 𝕄} {a b : ℝ}
    (hab : a < b) (hV : ContinuousOn V (Icc a b))
    (hD : ContinuousOn D (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hd : ∀ s ∈ Ioo a b, HasDerivAt V (D s) s)
    (hdd : ∀ s ∈ Ioo a b, HasDerivAt D (E s) s)
    (hu : ∀ s ∈ Icc a b, ∀ u ∈ Icc (0 : ℝ) 1, IsUnit (1 + u • (V s - 1)))
    (hZ : ContinuousOn (fun p : ℝ × ℝ ↦ walkLogResolvent (V p.1) p.2)
      (Icc a b ×ˢ Icc (0 : ℝ) 1))
    (hFint : ContinuousOn (fun p : ℝ × ℝ ↦ (V p.1 - 1) * walkLogResolvent (V p.1) p.2)
      (Icc a b ×ˢ Icc (0 : ℝ) 1)) :
    ContDiffOn ℝ 2 (fun s ↦ walkLogIntegral (V s)) (Icc a b) ∧
      ContinuousOn (fun s ↦ walkLogSecondIntegral (V s) (D s) (E s)) (Icc a b) ∧
      (∀ s ∈ Icc a b, HasDerivWithinAt (fun t ↦ walkLogIntegral (V t))
        (walkLogFirstIntegral (V s) (D s)) (Icc a b) s) ∧
      (∀ s ∈ Icc a b, HasDerivWithinAt (fun t ↦ walkLogFirstIntegral (V t) (D t))
        (walkLogSecondIntegral (V s) (D s) (E s)) (Icc a b) s) := by sorry
