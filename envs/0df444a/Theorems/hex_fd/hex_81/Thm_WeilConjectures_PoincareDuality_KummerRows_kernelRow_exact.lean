-- Prove2me | Theorems.hex_fd.hex_81.Thm_WeilConjectures_PoincareDuality_KummerRows_kernelRow_exact
-- name    : WeilConjectures.PoincareDuality.KummerRows.kernelRow_exact
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T04:56:52.26557+00:00
-- url     : https://prove2.me/theorems/fd81792e-2971-51b7-94e6-6139c4687f8f
-- title:
--   The kernel row is short exact
-- statement:
--   If $S$ is short exact and $0\to M\xrightarrow{a}S_1\xrightarrow{n}S_1\to0$ is short exact, the kernel row is short exact.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4f.hex_c6.Def_WeilConjectures_PoincareDuality_CurveDualityKummerRows

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.KummerRows
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
variable {C : Type*} [Category* C] [Abelian C]
variable (S : ShortComplex C) (n : ℕ)
variable {M : C} (a : M ⟶ S.X₁) (ha : a ≫ scalar n S.X₁ = 0)

theorem WeilConjectures.PoincareDuality.KummerRows.kernelRow_exact (hS : S.ShortExact)
    (hM : (ShortComplex.mk a (scalar n S.X₁) ha).ShortExact) :
    (kernelRow S n a ha).ShortExact := by sorry
