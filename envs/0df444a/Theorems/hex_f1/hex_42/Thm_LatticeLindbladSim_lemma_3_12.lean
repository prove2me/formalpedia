-- Prove2me | Theorems.hex_f1.hex_42.Thm_LatticeLindbladSim_lemma_3_12
-- name    : LatticeLindbladSim.lemma_3_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:09.914518+00:00
-- url     : https://prove2.me/theorems/f142ee1a-8631-541c-b9db-39db2a81d5d7
-- title:
--   Lemma 3.12 (corrected: ‖L‖ ≤ 1) — one collision step raises the exponential excitation moment by at most (1 + 2δ(t−1))
-- statement:
--   On $H_S\otimes\mathbb C^2$ ($H_S$ finite-dimensional) let $V=L\otimes\sigma^\dagger+L^\dagger\otimes\sigma$, $\hat n=\sigma^\dagger\sigma=|1\rangle\langle1|$ and $x^{\hat n}=I\otimes(|0\rangle\langle0|+x|1\rangle\langle1|)$. If $\|L\|\le1$, $\delta\ge0$ and $t\ge1$, then $e^{i\sqrt\delta V}t^{\hat n}e^{-i\sqrt\delta V}\preceq(1+2\delta(t-1))(2t-1)^{\hat n}$ in the Loewner order.
--
--   Differences from the source:
--   - correction: no bound on L → hypothesis ‖L‖ ≤ 1 (operator norm); reason: false without it: H_S = ℂ, L = π/(2√δ) (δ = 0.01, L ≈ 15.7), t = 2: on |0⟩ the left side is 1 + (t−1)sin²(√δL) = 2, the right side 1 + 2δ = 1.02. The proof uses ‖R_{1,0}(L)‖ ≤ 1, which needs ‖L‖ ≤ 1, and every use (Lemma 3.13, Eq. (2)) has ‖L‖ ≤ 1. Excluded: ‖L‖ > 1
--   - reading: the Hilbert space H_S → H_S = ℂ^ι for an arbitrary finite type ι; reason: H_S is the system of n qudits throughout the paper
--   - encoding: δ (time step) → δ ≥ 0; reason: √δ is real only for δ ≥ 0
-- source:
--   arXiv:2609.36203v1, Lemma 3.12, p. 16

import Mathlib
import Definitions.hex_6a.hex_12.Def_LatticeLindbladSim_Model
import Definitions.hex_f0.hex_9c.Def_LatticeLindbladSim_Dilation
import Definitions.hex_29.hex_26.Def_LatticeLindbladSim_Collision

set_option autoImplicit false

open Matrix
open scoped Matrix Kronecker ComplexOrder

namespace LatticeLindbladSim

/-- **Lemma 3.12** (arXiv:2609.36203v1, p. 16), corrected: `‖L‖ ≤ 1` added. Let
`V = L ⊗ σ† + L† ⊗ σ` on `H_S ⊗ ℂ²`, `n̂ = σ†σ = |1⟩⟨1|` and `t^{n̂} = I ⊗ (|0⟩⟨0| + t|1⟩⟨1|)`. If
`‖L‖ ≤ 1`, `δ ≥ 0` and `t ≥ 1`, then `e^{i√δV} t^{n̂} e^{−i√δV} ⪯ (1 + 2δ(t − 1))(2t − 1)^{n̂}` in the Loewner
order. -/
theorem lemma_3_12 {ι : Type} [Fintype ι] [DecidableEq ι] (L : Op ι) (hL : opNorm L ≤ 1)
    (δ t : ℝ) (hδ : 0 ≤ δ) (ht : 1 ≤ t) :
    let V : Op (ι × Fin 2) :=
      L ⊗ₖ (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ))ᴴ + Lᴴ ⊗ₖ Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)
    let pw (x : ℝ) : Op (ι × Fin 2) := (1 : Op ι) ⊗ₖ Matrix.diagonal ![(1 : ℂ), (x : ℂ)]
    (((1 + 2 * δ * (t - 1) : ℝ) : ℂ) • pw (2 * t - 1) -
        NormedSpace.exp ((Complex.I * (Real.sqrt δ : ℂ)) • V) * pw t *
          NormedSpace.exp ((-Complex.I * (Real.sqrt δ : ℂ)) • V)).PosSemidef := by sorry

end LatticeLindbladSim
