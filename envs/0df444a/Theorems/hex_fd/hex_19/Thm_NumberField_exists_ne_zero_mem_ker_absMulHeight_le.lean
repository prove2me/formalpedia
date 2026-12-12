-- Prove2me | Theorems.hex_fd.hex_19.Thm_NumberField_exists_ne_zero_mem_ker_absMulHeight_le
-- name    : NumberField.exists_ne_zero_mem_ker_absMulHeight_le
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-12T06:51:37.451767+00:00
-- url     : https://prove2.me/theorems/fd198c13-96e1-54d8-a057-51250aba71c3
-- title:
--   An integral kernel vector of bounded absolute height
-- statement:
--   Let $K$ be a number field of degree $d=[K\colon\mathbb Q]$ and discriminant $D_K$. Let $A$ be a matrix over $K$ with $m$ rows and $N$ columns, of rank $r<N$. There exists a nonzero vector $x\in\mathcal O_K^N$ with $Ax=0$ and
--
--   $$
--   H_{\mathrm{abs}}(x)\le |D_K|^{1/(2d)}\left(\sqrt N\,H_K(A)^{1/d}\right)^{r/(N-r)}.
--   $$
--
--   Here $H_K(A)$ is the multiplicative height of the matrix entries in the normalization over $K$. The bound also applies to rank zero, with the exponent $r/(N-r)$ then equal to zero.
-- source:
--   Ralf Stephan, Subspace Theorems, NumberField.exists_ne_zero_mem_ker_absMulHeight_le, https://github.com/rwst/Subspace-Theorems/blob/c98e05fbc89b07c4fca5f45e9a1d0bf7ac97c0ba/ArithmeticHeights/BombieriVaalerEntries.lean (Apache 2.0). Adapted to Lean 4.33.1 with the imported height definitions. Part of the proof of the integer-vector subspace theorem https://prove2.me/theorems/fce873f8-d594-4fb4-8f8a-e6c58c6ee72d.

import Definitions.hex_0e.hex_46.Def_Stephan_subspace_height_data

set_option autoImplicit false

section

open Finset Matrix Module NumberField Real

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}

open scoped Classical

theorem exists_ne_zero_mem_ker_absMulHeight_le (A : Matrix (Fin m) ι K)
    (hm : A.rank < Fintype.card ι) :
    ∃ x : ι → K, x ≠ 0 ∧ A.mulVec x = 0 ∧ (∀ j, IsIntegral ℤ (x j)) ∧
      absMulHeight x ≤
        |(NumberField.discr K : ℝ)| ^ (2 * finrank ℚ K : ℝ)⁻¹
          * (Real.sqrt (Fintype.card ι) * A.mulHeight ^ (finrank ℚ K : ℝ)⁻¹) ^
              ((A.rank : ℝ) / (Fintype.card ι - A.rank)) := by sorry

end NumberField

end
