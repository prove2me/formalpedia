-- Prove2me | Theorems.hex_f6.hex_6f.Thm_RefractedLevy2010_Bridges_scalePairRootDomains
-- name    : RefractedLevy2010.Bridges.scalePairRootDomains
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:28:39.633387+00:00
-- url     : https://prove2.me/theorems/f66fb733-d64d-529d-ae02-8bb2434d07ad
-- title:
--   Original and shifted scale-transform domains and strict ordering of inverse roots
-- statement:
--   Convexity and common Laplace tails identify both domains, including zero discount, and give strict inverse-root ordering at positive discount.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_a5.hex_ad.Thm_Kyprianou_Ch08_StageB_source_result81_convex_root_bridge

open AvramDividend.Classical RefractedLevy2010 MeasureTheory Filter Set
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

theorem RefractedLevy2010.Bridges.scalePairRootDomains {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ q : ℝ) (hδ : RefractedLevy2010.Standing X δ) (hq : 0 ≤ q) :
    IsScaleTransformDomainBridge X.ψ q ∧
    IsScaleTransformDomainBridge (fun θ => X.ψ θ - δ*θ) q ∧
    (0 < q → 0 < Phi X.ψ q ∧ Phi X.ψ q < Phi (fun θ => X.ψ θ - δ*θ) q)  := by sorry
