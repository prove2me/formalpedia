-- Prove2me | Theorems.hex_f2.hex_60.Thm_kestenGeometricConvolutionTailLimitV1
-- name    : kestenGeometricConvolutionTailLimitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:52:10.775047+00:00
-- url     : https://prove2.me/theorems/f2601365-a348-5e9d-82f0-2ac8bcb5a1f6
-- title:
--   Kesten dominated convergence for geometric convolution tails
-- statement:
--   For a regularly scaled tail with fixed convolution multipliers and positive mass at every positive threshold, the lower and shifted upper geometric mixtures have tail multipliers D r over one minus r and D over one minus r.
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.16; exponential-clock geometric grid

import Mathlib
import Theorems.hex_64.hex_02.Thm_Kyprianou_Ch07_kestenBoundSubexponentialConvolution
import Theorems.hex_7f.hex_3d.Thm_Kyprianou_Ch07_convolutionPowerOne
import Theorems.hex_98.hex_86.Thm_Kyprianou_Ch07_convolutionPowerProbability
open Filter
open scoped Topology
set_option autoImplicit false


open MeasureTheory Set
open scoped ENNReal

theorem kestenGeometricConvolutionTailLimitV1
    (G : Measure Real) [IsProbabilityMeasure G]
    (R : Real → Real) (r D : Real) (hr : 0 < r) (hr1 : r < 1) (hD : 0 < D)
    (hR : ∀ x : Real, 0 < x → 0 < R x)
    (hPos : ∀ x : Real, 0 < x → 0 < G (Ioi x))
    (hG : Tendsto (fun x : Real => (G (Ioi x)).toReal / R x) atTop (nhds D))
    (hConv : ∀ n : Nat, 2 ≤ n → Tendsto (fun x : Real =>
       ((Kyprianou.Ch07.convolutionPower G n) (Ioi x)).toReal /
       ((n : Real) * (G (Ioi x)).toReal)) atTop (nhds (1:Real))) :
    let a (x : Real) (n : Nat) :=
      ((Kyprianou.Ch07.convolutionPower G n) (Ioi x)).toReal / R x
    Tendsto (fun x : Real => (1-r) * ∑' n : Nat, r^n * a x n) atTop
      (nhds (D * r / (1-r))) ∧
    Tendsto (fun x : Real => (1-r) * ∑' n : Nat, r^n * a x (n+1)) atTop
      (nhds (D / (1-r))) := by sorry
