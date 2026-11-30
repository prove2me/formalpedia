-- Prove2me | Theorems.hex_ff.hex_e0.Thm_Auto_aux_mToK_doublyCauchySchwarzKernel
-- name    : Auto.aux_mToK_doublyCauchySchwarzKernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:02:25.369298+00:00
-- url     : https://prove2.me/theorems/ffe0e7f5-8158-486a-92b0-887bd87d80d5
-- title:
--   Auto: aux m To K doubly Cauchy Schwarz Kernel
-- statement:
--   Auxiliary for Proposition `Auto.doublyCauchySchwarzKernel_memW0`,
--    formalized as
--   `cauchySchwarzAtNMinusOne`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L3148-L3170
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L3148-L3170

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_mToK_doublyCauchySchwarzKernel
    (k J : ℕ) (hk : 1 ≤ k) (rho : Fin J → MKernel k)
    (phi : Fin J → ℝ → ℝ) (hrho : ∀ j, MemW0 (rho j))
    (hphi : ∀ j, MemW0 (phi j)) (i : Fin k) :
    mToK k hk (doublyCauchySchwarzKernel rho phi i) =
      doublyCancellativeKernel (k + 1) J (fun j => mToK k hk (rho j)) phi := by sorry
