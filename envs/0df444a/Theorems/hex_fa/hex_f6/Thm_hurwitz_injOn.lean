-- Prove2me | Theorems.hex_fa.hex_f6.Thm_hurwitz_injOn
-- name    : hurwitz_injOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:16:19.104703+00:00
-- url     : https://prove2.me/theorems/faf6571d-4fec-51e2-9797-094598daf86f
-- title:
--   hurwitz inj On: hurwitz inj On
-- statement:
--   **Hurwitz's theorem.** A locally uniform limit of injective holomorphic functions on a
--   connected open set, whose derivative does not vanish at some point, is injective.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2469-L2518
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2469-L2518

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric Filter Topology Set

theorem hurwitz_injOn {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hF : ∀ i, DifferentiableOn ℂ (F i) U) (hinj : ∀ i, InjOn (F i) U)
    (hconv : TendstoLocallyUniformlyOn F f l U) {z0 : ℂ} (hz0 : z0 ∈ U)
    (hd : deriv f z0 ≠ 0) : InjOn f U := by sorry
