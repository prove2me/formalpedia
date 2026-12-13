-- Prove2me | Theorems.hex_f3.hex_5d.Thm_KLP2012_Bridges_erlangScaleReadback
-- name    : KLP2012.Bridges.erlangScaleReadback
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:42:52.712714+00:00
-- url     : https://prove2.me/theorems/f35d6c7d-0bab-5539-a278-46b9cb8ab233
-- title:
--   Erlang-2 scale readback as three exponential modes
-- statement:
--   The three exponential modes have the exact rational Laplace transform at all sufficiently large parameters. Positive-reserve continuity identifies them with the source scale.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), Erlang example.

import Mathlib
open MeasureTheory Set Filter
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.erlangScaleReadback (c a b p β : ℝ) (hc : c≠0)
    (hab : a<b) (hap : b<p) (hp0 : 0<p) (hpβ : p≤β)
    (ha : (c*a-101/10)*(1+a)^2+10=0)
    (hb : (c*b-101/10)*(1+b)^2+10=0)
    (hp : (c*p-101/10)*(1+p)^2+10=0)
    (W : ℝ → ℝ) (hW : ContinuousOn W (Ioi 0))
    (hL : ∀ θ>β,
      IntegrableOn (fun y=>Real.exp (-θ*y)*W y) (Ioi (0:ℝ)) ∧
      (∫ y in Ioi (0:ℝ),Real.exp (-θ*y)*W y) =
        (c*θ-10*(1-((1+θ)⁻¹)^2)-1/10)⁻¹) :
    let A := (1+a)^2/(c*(a-b)*(a-p))
    let B := (1+b)^2/(c*(b-a)*(b-p))
    let C := (1+p)^2/(c*(p-a)*(p-b))
    ∀ x>0,W x=A*Real.exp (a*x)+B*Real.exp (b*x)+C*Real.exp (p*x) := by sorry
