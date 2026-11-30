-- Prove2me | Theorems.hex_53.hex_bb.Thm_mme_strassen_lt_three_mul_of_tau_value_surplus
-- name    : mme_strassen_lt_three_mul_of_tau_value_surplus
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-08-25T08:52:20.075189+00:00
-- url     : https://prove2.me/theorems/53bbc761-615d-42e1-97a4-38b7cd393b90
-- title:
--   A strict fixed-tau value surplus forces a strict exponent bound
-- statement:
--   Let $T$ be an order-three tensor. Suppose its asymptotic rank is at most $R\ge0$, it has tau-value at least $V\ge1$ at a fixed parameter $\tau>0$, and $V>R$. Then the Strassen-form matrix-multiplication exponent satisfies
--
--   $$
--   \omega_K^{\mathrm{Str}}<3\tau.
--   $$
--
--   Indeed, if $\tau\le\omega_K^{\mathrm{Str}}/3$, tau-value monotonicity transports the fixed-parameter witness to parameter $\omega_K^{\mathrm{Str}}/3$. The proved tau-value/rank bridge would then give $V\le R$, contradicting the strict surplus. This statement contains no exponent bound among its hypotheses.
-- source:
--   A direct fixed-parameter consequence of Schönhage's asymptotic sum inequality and the asymptotic-rank formulation of Strassen's tensor value; see A. Schönhage, Partial and Total Matrix Multiplication, SIAM J. Comput. 10(3), 1981, and Ran Duan, Hongxun Wu, and Renfei Zhou, Faster Matrix Multiplication via Asymmetric Hashing, FOCS 2023, Theorem 3.2.

import Definitions.hex_a4.hex_db.Def_mme_tau_value
import Theorems.hex_93.hex_40.Thm_mme_tau_value_le_of_asymptoticRank_le

open MME BigOperators Filter

universe u

theorem mme_strassen_lt_three_mul_of_tau_value_surplus
    {K : Type u} [Field K] {T : TensorObj K 3} {tau V R : ℝ}
    (htau : 0 < tau) (hV_one : 1 ≤ V) (hR_nonneg : 0 ≤ R)
    (hR : tensorAsymptoticRank T ≤ R)
    (hV : HasTauValueAtLeast T tau V)
    (hsurplus : R < V) :
    matMulExp_strassen K < 3 * tau := by sorry
