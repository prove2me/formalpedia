-- Prove2me | Theorems.hex_f0.hex_8b.Thm_scale_hyps
-- name    : scale_hyps
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:46:50.119635+00:00
-- url     : https://prove2.me/theorems/f08b3de0-303a-5d66-9561-080bf1bbf024
-- title:
--   scale hyps: scale hyps
-- statement:
--   The rescaled maps `G_s(z) = G(s z)`, `0 < s < 1`, are holomorphic and injective on a
--   neighbourhood `ball 0 (1/s)` of the closed unit disk.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3427-L3444
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3427-L3444

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Real Metric

theorem scale_hyps {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1)) (hinj : Set.InjOn G (ball 0 1))
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    closedBall (0 : ℂ) 1 ⊆ ball 0 (1 / s) ∧
      DifferentiableOn ℂ (fun z => G ((s : ℂ) * z)) (ball 0 (1 / s)) ∧
      Set.InjOn (fun z => G ((s : ℂ) * z)) (ball 0 (1 / s)) := by sorry
