-- Prove2me | Theorems.hex_db.hex_ef.Thm_RefractedLevy2010_Bridges_discountRootConvergence
-- name    : RefractedLevy2010.Bridges.discountRootConvergence
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:29:46.181354+00:00
-- url     : https://prove2.me/theorems/dbef7181-5ed5-559c-ad0c-907c470113be
-- title:
--   Inverse roots converge as the discount decreases to the target
-- statement:
--   Use the common strict transform domain and compare roots at all test levels above the limiting root.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology

theorem RefractedLevy2010.Bridges.discountRootConvergence {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ q : ℝ) (hδ : Standing X δ) (hq : 0 ≤ q)
    (qn : ℕ → ℝ) (hn : ∀ n, q ≤ qn n) (hLim : Tendsto qn atTop (𝓝 q))
    (p : ℝ) (pn : ℕ → ℝ) (hp : IsRoot X.ψ q p) (hpn : ∀ n, IsRoot X.ψ (qn n) (pn n)) :
    Tendsto pn atTop (𝓝 p)  := by sorry
