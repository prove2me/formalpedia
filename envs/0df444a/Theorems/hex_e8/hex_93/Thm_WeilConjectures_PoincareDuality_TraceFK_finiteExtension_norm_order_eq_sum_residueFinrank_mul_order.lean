-- Prove2me | Theorems.hex_e8.hex_93.Thm_WeilConjectures_PoincareDuality_TraceFK_finiteExtension_norm_order_eq_sum_residueFinrank_mul_order
-- name    : WeilConjectures.PoincareDuality.TraceFK.finiteExtension_norm_order_eq_sum_residueFinrank_mul_order
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:51:59.997627+00:00
-- url     : https://prove2.me/theorems/e8932bb9-2c0d-54ed-abd2-473059601706
-- title:
--   Order of a norm over a discrete valuation ring
-- statement:
--   Let $A$ be a DVR with fraction field $K$, $B$ a finite free Dedekind $A$-algebra with fraction field $L$. For $f\in L^\times$, $\operatorname{ord}_A(N_{L/K}f)=\sum_{\mathfrak P}[\kappa(\mathfrak P):\kappa(\mathfrak m)]\operatorname{ord}_{\mathfrak P}(f)$.
-- source:
--   Stacks Project, Tag 02RT; Serre, Local Fields, I, §4; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7c.hex_5d.Def_WeilConjectures_PoincareDuality_TraceFKChartNormRationalOrder

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open scoped WithZero
open Ideal IsDedekindDomain IsLocalRing Module

theorem WeilConjectures.PoincareDuality.TraceFK.finiteExtension_norm_order_eq_sum_residueFinrank_mul_order
    {A B K L : Type*}
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDedekindDomain B] [Algebra A B]
    [Module.IsTorsionFree A B] [Module.Free A B] [Module.Finite A B]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra B L] [IsFractionRing B L]
    [Algebra K L] [Algebra A L] [IsScalarTower A K L] [IsScalarTower A B L]
    [IsLocalization (Algebra.algebraMapSubmonoid B (nonZeroDivisors A)) L]
    (x : Lˣ) :
    let p : HeightOneSpectrum A :=
      ⟨maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime,
        IsDiscreteValuationRing.not_a_field A⟩
    finiteExtensionOrder p (Units.map (Algebra.norm K (S := L)) x) =
      ∑ᶠ q : HeightOneSpectrum B, (q.asIdeal.inertiaDeg A : ℤ) *
        finiteExtensionOrder q x := by sorry
