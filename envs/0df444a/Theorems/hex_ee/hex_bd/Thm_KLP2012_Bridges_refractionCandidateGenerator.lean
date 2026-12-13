-- Prove2me | Theorems.hex_ee.hex_bd.Thm_KLP2012_Bridges_refractionCandidateGenerator
-- name    : KLP2012.Bridges.refractionCandidateGenerator
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:20:16.244324+00:00
-- url     : https://prove2.me/theorems/eebd4001-546c-535c-9db6-a686fcbbd546
-- title:
--   Exact generator identities for the candidate refraction value
-- statement:
--   At and below the candidate threshold the discounted generator residual is zero; strictly above it the generator with maximum dividend rate gives the matching identity. This pins down both pieces of the source HJB verification.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open KLP2012
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.refractionCandidateGenerator
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (Wtilde : ℝ → ℝ)
    (hWtilde : IsScale (fun θ => X.ψ θ - δ*θ) q Wtilde)
    (p φ : ℝ) (hp : IsRoot X.ψ q p)
    (hφ : IsRoot (fun θ => X.ψ θ - δ*θ) q φ)
    (hcm : CompletelyMonotoneDensity X)
    (a : ℝ) (ha : IsGreatest (aMinimizers W) a)
    (b : ℝ) (hb : IsGreatest (bMinimizers Wtilde W q δ φ) b) :
  generatorIdentities X q δ b (refractionValue Wtilde W q δ φ b) := by sorry
