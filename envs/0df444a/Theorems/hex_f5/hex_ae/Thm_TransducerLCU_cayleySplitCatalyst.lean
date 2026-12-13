-- Prove2me | Theorems.hex_f5.hex_ae.Thm_TransducerLCU_cayleySplitCatalyst
-- name    : TransducerLCU.cayleySplitCatalyst
-- status  : Proved
-- author  : @Yuxin
-- created : 2026-12-13T13:10:38.942235+00:00
-- url     : https://prove2.me/theorems/f5ae1687-a9da-5780-8ddb-ac3e1eeb1acd
-- title:
--   Cayley public action and exact catalyst Gram matrix
-- statement:
--   For Hermitian unitary branches with signal matrices $H_j$, a fixed preparation of probabilities $q_j$, and shared slot counts $C_j$, let $Y=\sum_j q_jH_j$. The split Cayley clock transduces $\operatorname{Cay}(Y)$ and has a catalyst map $\Gamma$ with $\Gamma^\dagger\Gamma=2(1+\sum_j q_j C_j)(I+Y^2)^{-1}-I$. This is the exact catalyst identity of Theorem 4.1, including the case of all free branches.
-- source:
--   Auxiliary construction for arXiv:2609.40073v1, Sec. 4.1 and Assumption 2.1.

import Mathlib
import Definitions.hex_30.hex_ad.Def_TransducerLCU_CayleyTransducer

open Matrix TransducerLCU
open scoped Matrix.Norms.L2Operator

theorem TransducerLCU.cayleySplitCatalyst
    {Sys Sig Ix : Type} [Fintype Sys] [DecidableEq Sys] [Fintype Sig]
    [DecidableEq Sig] [Fintype Ix] [DecidableEq Ix] (i0 : Ix) (sig0 : Sig) {r : ℕ}
    (D : SharedCircuits (Sig × Sys) Ix r)
    (q : Ix → ℝ) (hq : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1)
    (Up : Matrix Ix Ix ℂ) (hUp : Up ∈ Matrix.unitaryGroup Ix ℂ)
    (hUp0 : ∀ j, Up j i0 = (Real.sqrt (q j) : ℂ))
    (P : Fin r → Matrix (Sig × Sys) (Sig × Sys) ℂ) (Hm : Ix → Matrix Sys Sys ℂ)
    (hP : ∀ i, P i ∈ Matrix.unitaryGroup (Sig × Sys) ℂ)
    (hHm : ∀ j, IsHermitianBlockEncoding (D.U P j) sig0 (Hm j)) :
    let Y : Matrix Sys Sys ℂ := ∑ j, (q j : ℂ) • Hm j
    let S := cayleySplit D i0 sig0 Up P
    ∃ Γ, IsTransducer S (cayley Y) Γ ∧
      Γᴴ * Γ = ((2 * (1 + ∑ j, q j * D.C j) : ℝ) : ℂ) • (1 + Y * Y)⁻¹ - 1 := by sorry
