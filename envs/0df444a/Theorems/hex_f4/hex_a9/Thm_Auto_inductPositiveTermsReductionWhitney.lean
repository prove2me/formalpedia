-- Prove2me | Theorems.hex_f4.hex_a9.Thm_Auto_inductPositiveTermsReductionWhitney
-- name    : Auto.inductPositiveTermsReductionWhitney
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:29:03.591221+00:00
-- url     : https://prove2.me/theorems/f4a967f4-2f63-4bee-bba6-9ae5c0db0845
-- title:
--   Auto: induct Positive Terms Reduction Whitney
-- statement:
--   **Proposition (induct positive terms - reduction variant, Whitney).**
--
--   Let $a\in {\rm A}$. Let $M_j:\mathbb{R}^2\to \mathbb{R}$ be of the form
--
--   $$
--   M_j=\Psi_{(a(j))}
--   $$
--
--   for every $j\in\mathbb{Z}$, where $\Psi:\mathbb{R}^2\to \mathbb{R}$ is a Schwartz function
--   satisfying $\Psi(u_0,u_1)=\Psi(u_1,u_0)$ for all $u=(u_0,u_1)\in\mathbb{R}^2$, and (`p1-on-W_pos`),
--   (`p1-on-W_supp`), (`p1-on-W_der`), (`p1-on-W_decay`). Then with $\mathbf{M}=(M_j)_{j\in\mathbb{Z}}$,
--
--   $$
--   \|\mathbf{M}\|_{\rm M(1)} \le C_{\text{induct positive terms - reduction variant, Whitney}},
--   $$
--
--   where
--
--   $$
--   C_{\text{induct positive terms - reduction variant, Whitney}}
--   =11C_{\text{induct positive terms - reduction variant, Whitney, with gap}}.
--   $$
--
--   See also `Auto.inductPositiveTermsReductionWhitney`,
--   `Auto.inductPositiveTermsReductionWhitneyGap`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L5786-L5832
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L5786-L5832

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section

theorem Auto.inductPositiveTermsReductionWhitney {n : ℕ} (hn : 2 ≤ n)
    (a : ℤ → ℝ) (ha : SpacedSequence a)
    (phi0 phi1 : SchwartzMap ℝ ℝ) (hpair : uniPair phi0 phi1)
    (Psi : WhitneyKernelData) :
    kernelSequenceSeminorm n 1 (by omega) (by omega)
      (aux_whitneySequence Psi.kernel a) ≤
        ENNReal.ofReal (C_inductPositiveTermsReductionWhitney n) := by sorry
