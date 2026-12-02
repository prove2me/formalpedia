-- Prove2me | Theorems.hex_f6.hex_01.Thm_HKOT23_BHH_barenco_control_recursion_exists
-- name    : HKOT23.BHH.barenco_control_recursion_exists
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T09:44:04.86995+00:00
-- url     : https://prove2.me/theorems/f60105fa-0504-5484-a2e2-6cca2877bc25
-- title:
--   The five-factor controlled-unitary identity with an internally constructed square root
-- statement:
--   For every finite complex unitary $U$, there is a unitary square root $V$, with $V^2=U$, satisfying the following controlled block identity for both Boolean values $f$. Define $A_f=\operatorname{diag}(V,V)$ and $S_f=\left(\begin{smallmatrix}0&I\\I&0\end{smallmatrix}\right)$ when $f$ is true, and let both be the identity when $f$ is false. Then $$A_f S_f\operatorname{diag}(I,V^*)S_f\operatorname{diag}(I,V)=\operatorname{diag}(I,U_f),$$ where $U_f=U$ for true $f$ and $U_f=I$ otherwise. All blocks have the original matrix dimension. This is the exact algebraic recursion identity; gate placement and circuit resource estimates are separate results.
-- source:
--   Barenco et al., Elementary gates for quantum computation, Lemma 7.5: https://arxiv.org/pdf/quant-ph/9503016. Source-aligned local formalization supporting HKOT23 Appendix C.

import Mathlib
import Theorems.hex_80.hex_ac.Thm_HKOT23_BHH_unitary_square_root
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.barenco_control_recursion_exists {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix.unitaryGroup I ℂ) :
    ∃ V : Matrix.unitaryGroup I ℂ,V*V=U ∧ ∀ flag : Bool,
      (if flag then Matrix.fromBlocks V.val 0 0 V.val else (1:Matrix (I ⊕ I) (I ⊕ I) ℂ))*
        (if flag then Matrix.fromBlocks 0 (1:Matrix I I ℂ) 1 0 else 1)*
        (Matrix.fromBlocks (1:Matrix I I ℂ) 0 0 V.val.conjTranspose)*
        (if flag then Matrix.fromBlocks 0 (1:Matrix I I ℂ) 1 0 else 1)*
        (Matrix.fromBlocks (1:Matrix I I ℂ) 0 0 V.val)=
        Matrix.fromBlocks (1:Matrix I I ℂ) 0 0 (if flag then U.val else 1) := by sorry
