-- Prove2me | Theorems.hex_f9.hex_aa.Thm_canonicalRawStoppedPositiveHeightCountHasExactMeanV1
-- name    : canonicalRawStoppedPositiveHeightCountHasExactMeanV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T23:54:44.159831+00:00
-- url     : https://prove2.me/theorems/f9aa6d86-f500-502a-bc9d-6ac9e4cfacde
-- title:
--   Exact mean of the canonical raw stopped positive height count
-- statement:
--   On a canonical positive Poisson ladder path with an independent lifetime with exponential survival, the expected raw stopped jump count for selected positive height increments is the integrated lifetime survival factor times the intensity of the selected bivariate mark band.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Theorems.hex_22.hex_05.Thm_canonicalIndependentLifetimeSelectedMarkCountMeanV1
import Theorems.hex_75.hex_d2.Thm_stoppedNonnegativePathLeftSupMatchesFiniteLeftLimitV1
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.NNReal.Lemmas

open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch05
open scoped NNReal Topology ENNReal Classical
set_option autoImplicit false

theorem canonicalRawStoppedPositiveHeightCountHasExactMeanV1
    {Ω : Type} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (nu : Measure (ℝ × ℝ)) [SigmaFinite nu]
    (K : ℕ → Ω → ℕ) (Z : ℕ → ℕ → Ω → ℝ × (ℝ × ℝ))
    (hd : IsPoissonPointFamily K Z ((volume : Measure ℝ).prod nu) Q)
    (mu : Measure (WithTop NNReal)) [IsProbabilityMeasure mu]
    (X Y : NNReal → Ω → ℝ)
    (h0 : ∀ w, X 0 w = 0 ∧ Y 0 w = 0)
    (hPaths : ∀ᵐ w ∂Q, Monotone (fun s => X s w) ∧ Monotone (fun s => Y s w))
    (hDistinct : ∀ᵐ w ∂Q, ∀ i j : ℕ × ℕ, i.2 < K i.1 w → j.2 < K j.1 w →
      (Z i.1 i.2 w).1 = (Z j.1 j.2 w).1 → i = j)
    (hJump : ∀ᵐ w ∂Q,
      (∀ i : ℕ × ℕ, i.2 < K i.1 w → 0 < (Z i.1 i.2 w).1 →
        let s := (Z i.1 i.2 w).1.toNNReal
        (X s w-Function.leftLim (fun r => X r w) s,
          Y s w-Function.leftLim (fun r => Y r w) s) = (Z i.1 i.2 w).2) ∧
      (∀ s : NNReal, 0 < s → 0 < Y s w-Function.leftLim (fun r => Y r w) s →
        ∃ i : ℕ × ℕ, i.2 < K i.1 w ∧ (Z i.1 i.2 w).1 = (s:ℝ)))
    (At : Set NNReal) (Ah : Set ℝ) (ht : MeasurableSet At) (hh : MeasurableSet Ah)
    (hpos : ∀ v ∈ Ah, 0 < v) (h : NNReal) (eta : ℝ)
    (hLife : ∀ s : NNReal, mu (Ioi (s:WithTop NNReal)) =
      ENNReal.ofReal (Real.exp (-eta*(s:ℝ)))) :
    let T := (fun s : NNReal => (s:ℝ)) '' At
    let H := (fun s : NNReal => (s:ℝ)) ⁻¹' Ah
    let p (z : Ω × WithTop NNReal) (s : NNReal) : WithTop NNReal × WithTop NNReal :=
      if (s:WithTop NNReal) < z.2 then ((X s z.1).toNNReal,(Y s z.1).toNNReal) else (⊤,⊤)
    let rawCount (a : NNReal → WithTop NNReal × WithTop NNReal) :=
      let xl (s : NNReal) := ⨆ r : NNReal, if r < s then (a r).1 else ⊥
      let yl (s : NNReal) := ⨆ r : NNReal, if r < s then (a r).2 else ⊥
      ∑' s : NNReal, if 0 < s ∧ s ≤ h ∧ (a s).1 ≠ ⊤ ∧ (a s).2 ≠ ⊤ ∧
        xl s ≠ ⊤ ∧ yl s ≠ ⊤ ∧
        (a s).1.untopD 0 - (xl s).untopD 0 ∈ At ∧
        (a s).2.untopD 0 - (yl s).untopD 0 ∈ H then (1:ENNReal) else 0
    (∫⁻ z : Ω × WithTop NNReal, rawCount (p z) ∂(Q.prod mu)) =
      (∫⁻ s : ℝ in Ioc 0 (h:ℝ), ENNReal.ofReal (Real.exp (-eta*s)) ∂volume) *
        nu (T ×ˢ Ah) := by sorry
