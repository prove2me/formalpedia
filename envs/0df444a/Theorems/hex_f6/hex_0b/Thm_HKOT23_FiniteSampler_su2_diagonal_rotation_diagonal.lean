-- Prove2me | Theorems.hex_f6.hex_0b.Thm_HKOT23_FiniteSampler_su2_diagonal_rotation_diagonal
-- name    : HKOT23.FiniteSampler.su2_diagonal_rotation_diagonal
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-08T19:20:18.400581+00:00
-- url     : https://prove2.me/theorems/f60b1678-2970-5ad7-80e1-c0118594edd1
-- title:
--   Diagonal–rotation–diagonal factorization of SU(2)
-- statement:
--   Every special unitary two by two matrix is a product of a determinant-one phase diagonal, a real planar rotation, and a second determinant-one phase diagonal. The three angles are real and may depend on the input matrix.
-- source:
--   Implementation auxiliary for finite tomography in Haah et al., https://arxiv.org/abs/2302.14066, Appendix C

import Mathlib
open Matrix Complex

theorem HKOT23.FiniteSampler.su2_diagonal_rotation_diagonal (U : specialUnitaryGroup (Fin 2) ℂ) :
    ∃ α β θ : ℝ,
      U.val =
        (!![Complex.exp ((α:ℂ)*I), 0; 0, Complex.exp ((-α:ℝ)*I)] : Matrix (Fin 2) (Fin 2) ℂ) *
        !![(Real.cos θ : ℂ), (Real.sin θ : ℂ); -(Real.sin θ : ℂ), (Real.cos θ : ℂ)] *
        !![Complex.exp ((β:ℂ)*I), 0; 0, Complex.exp ((-β:ℝ)*I)] := by sorry
