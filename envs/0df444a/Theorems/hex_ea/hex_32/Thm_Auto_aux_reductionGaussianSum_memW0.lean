-- Prove2me | Theorems.hex_ea.hex_32.Thm_Auto_aux_reductionGaussianSum_memW0
-- name    : Auto.aux_reductionGaussianSum_memW0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:52:22.062144+00:00
-- url     : https://prove2.me/theorems/ea324b3e-c682-48c6-b1c9-6c498b17e331
-- title:
--   Auto: aux reduction Gaussian Sum mem W0
-- statement:
--   The finite Gaussian sum is a Wiener-space kernel.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6135-L6158
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6135-L6158

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_reductionGaussianSum_memW0 {n : ℕ} (D : ReductionData) (h : ℕ)
    (w : aux_ReductionGaussianExpansionWitness (n := n) D h)
    (m : Fin 2 → ℕ) (j : ℤ) : MemW0 (aux_reductionGaussianSum D h w m j) := by sorry
