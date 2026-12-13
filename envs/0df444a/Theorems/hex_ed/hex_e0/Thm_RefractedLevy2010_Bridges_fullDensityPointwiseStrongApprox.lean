-- Prove2me | Theorems.hex_ed.hex_e0.Thm_RefractedLevy2010_Bridges_fullDensityPointwiseStrongApprox
-- name    : RefractedLevy2010.Bridges.fullDensityPointwiseStrongApprox
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:46:59.251792+00:00
-- url     : https://prove2.me/theorems/ede05ca1-b536-5be6-9c3f-2f260f1967b6
-- title:
--   Full occupation density kernels converge pointwise under strong approximation
-- statement:
--   Combine convergent roots and compact scale limits, including both branches of the refracted kernel and the derivative tail.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 1200000

theorem RefractedLevy2010.Bridges.fullDensityPointwiseStrongApprox
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (δ : ℝ) (hδ : Standing X δ) (hUBV : ¬ X.BoundedVariation)
    (𝓕n : ℕ → Filtration ℝ≥0 mΩ)
    (Xn : ∀ n, SpectrallyNegativeLevy P (𝓕n n))
    (happrox : StrongApprox X Xn δ)
    (b x : ℝ) (q : ℝ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (p r : ℝ) (hp : IsRoot X.ψ q p)
    (hr : IsRoot (fun θ => X.ψ θ - δ*θ) q r)
    (Wn Vn : ℕ → ℝ → ℝ) (pn rn : ℕ → ℝ)
    (hWn : ∀ n, IsScaleFunction (Xn n) q (Wn n))
    (hVn : ∀ n, IsScale (fun θ => (Xn n).ψ θ - δ*θ) q (Vn n))
    (hpn : ∀ n, IsRoot (Xn n).ψ q (pn n))
    (hrn : ∀ n, IsRoot (fun θ => (Xn n).ψ θ - δ*θ) q (rn n)) :
    ∀ y : ℝ, Tendsto (fun n => fullDensity (Wn n) (Vn n) δ b (pn n) (rn n) x y)
      atTop (𝓝 (fullDensity W V δ b p r x y))  := by sorry
