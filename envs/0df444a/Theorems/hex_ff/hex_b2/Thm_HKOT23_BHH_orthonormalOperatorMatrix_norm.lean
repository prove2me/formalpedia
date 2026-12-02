-- Prove2me | Theorems.hex_ff.hex_b2.Thm_HKOT23_BHH_orthonormalOperatorMatrix_norm
-- name    : HKOT23.BHH.orthonormalOperatorMatrix_norm
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:18:02.921588+00:00
-- url     : https://prove2.me/theorems/ffb27f95-b1cc-5de5-9c82-9084cf8499d7
-- title:
--   Orthonormal operator coordinates preserve the norm
-- statement:
--   Let $E$ be a complex Hilbert space, let $(b_i)_{i\in I}$ be an orthonormal basis indexed by a finite set, and let $T:E\to E$ be continuous and complex linear. Its coordinate matrix $[T]_b$, with entries $\langle b_i,Tb_j\rangle$, satisfies
--   $$\|[T]_b\|_{\rm op}=\|T\|_{\rm op}.$$
--
--   This transfers operator norm estimates exactly between abstract tensor spaces and finite Euclidean matrix coordinates.
-- source:
--   Local Lean source: `Solutions/HKOT23TensorOperatorCoordinates.lean`, lines 40–48 (module `Solutions.HKOT23TensorOperatorCoordinates`). Supporting formalization for the frame, overlap, and local-Hamiltonian arguments of BHH16 (https://arxiv.org/pdf/1208.0692v4), as used by HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2).

import Definitions.hex_e5.hex_93.Def_HKOT23Verified_HKOT23TensorOperatorCoordinates
import Mathlib
set_option autoImplicit false
open scoped TensorProduct Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.orthonormalOperatorMatrix_norm {E I : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Fintype I] [DecidableEq I]
    (b : OrthonormalBasis I ℂ E) (T : E →L[ℂ] E) :
    ‖HKOT23.BHH.orthonormalOperatorMatrix b T‖=‖T‖ := by sorry
