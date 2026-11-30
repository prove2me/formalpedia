-- Prove2me | Theorems.hex_f7.hex_fe.Thm_Palomar_splitLevi_mem_spin_isometry_range_iff_det_square
-- name    : Palomar.splitLevi_mem_spin_isometry_range_iff_det_square
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T09:36:56.982544+00:00
-- url     : https://prove2.me/theorems/f7fe5c49-3f53-5028-9105-ea3432e96567
-- title:
--   Palomar: split Levi mem spin isometry range iff det square
-- statement:
--   The Palomar construction uses the split Levi mem spin isometry range iff det square property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Solution.lean#L153-L190
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Solution.lean#L153-L190

import Definitions.hex_de.hex_1f.Def_Spinor
import Definitions.hex_79.hex_a6.Def_Spinor_Solution
set_option autoImplicit false
open Palomar
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V) [Invertible (2 : K)]

theorem Palomar.splitLevi_mem_spin_isometry_range_iff_det_square
    {W : Submodule K V} [FiniteDimensional K V] [FiniteDimensional K W]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K W) (i : ι) (g : W ≃ₗ[K] W) :
    QuadraticForm.dualProdIsometry (R := K) g ∈
        Set.range (spinIsometryEquiv (Q := QuadraticForm.dualProd K W)) ↔
      ∃ u : Kˣ, LinearEquiv.det g = u ^ 2 := by sorry
