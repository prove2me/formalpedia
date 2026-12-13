-- Prove2me | Theorems.hex_f1.hex_df.Thm_RefractedLevy2010_Bridges_oneSidedUpperPositive
-- name    : RefractedLevy2010.Bridges.oneSidedUpperPositive
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:26:23.071827+00:00
-- url     : https://prove2.me/theorems/f1df65dd-6255-5121-8d2e-86d430ab0de4
-- title:
--   One-sided refracted upper exit at positive discount
-- statement:
--   Translate and exhaust the lower boundary in Theorem 4; the normalized scale ration converges to the ratio of h-functions.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 700000

theorem RefractedLevy2010.Bridges.oneSidedUpperPositive {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] (X : SpectrallyNegativeLevy P 𝓕)
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ b a x q : ℝ) (hδ : Standing X δ) (hxa : x ≤ a) (hba : b ≤ a) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (p : ℝ) (hp : IsRoot X.ψ q p) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U) :
    exitValue P q (upper U a) Set.univ = h V δ b p x / h V δ b p a  := by sorry
