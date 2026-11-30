-- Prove2me | Theorems.hex_dd.hex_ce.Thm_hasFDerivAt_herglotzWave
-- name    : hasFDerivAt_herglotzWave
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:39:51.074545+00:00
-- url     : https://prove2.me/theorems/ddce7247-4aa2-59a8-ac46-3ecc4cefab1e
-- title:
--   has FDeriv At herglotz Wave: has FDeriv At herglotz Wave
-- statement:
--   Real derivative of the Herglotz wave function:
--   `D u_a(z) w = -(ik/2)(w f₀(z) + w̄ c₋₁(z))`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8980-L8984
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8980-L8984

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex

theorem hasFDerivAt_herglotzWave (k : ℝ) (a : CircFun) (z : ℂ) :
    HasFDerivAt (herglotzWave k a)
      (((circCoeff 0).restrictScalars ℝ) ∘L
        (ContinuousLinearMap.mul ℝ CircFun (herglotzDir k a z)) ∘L herglotzPhase k) z := by sorry
