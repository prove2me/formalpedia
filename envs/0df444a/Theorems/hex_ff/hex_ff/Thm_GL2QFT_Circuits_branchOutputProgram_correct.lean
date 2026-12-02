-- Prove2me | Theorems.hex_ff.hex_ff.Thm_GL2QFT_Circuits_branchOutputProgram_correct
-- name    : GL2QFT.Circuits.branchOutputProgram_correct
-- status  : Proved
-- author  : @marozols
-- created : 2026-12-02T10:38:42.000143+00:00
-- url     : https://prove2.me/theorems/ffff5fc4-07f8-5b18-b6a9-f3da43365558
-- title:
--   Correctness of the base-field program for quadratic-branch arguments
-- statement:
--   Let $D$ be field data with $q>2$, and write its quadratic field as $E=\mathbb F_q[\tau]/(\tau^2+u\tau+v)$. Consider a valid branch ratio $r=a+b\tau$, a branch bit $\beta$, and a character exponent label $\gamma$. The coordinate program forms
--   $$
--   c=1+a,\quad \Delta=c^2-ucb+vb^2,\quad d=\Delta^{q-2},
--   $$
--   $$
--   s=c^{q-2},\quad n_0=1-(c-ub)d,\quad n_1=bd.
--   $$
--   It selects $(1,(1,0))$ at $r=\pm1$, selects $(s,(1,0))$ on an ordinary split row, and selects $(1,(n_0,n_1))$ on an ordinary nonsplit row.
--
--   This selection agrees with the prescribed field arguments:
--   $$
--   (S,N_0+N_1\tau)=\begin{cases}
--   (1,1),&r=\pm1,\\
--   ((1+r)^{-1},1),&\beta=\mathrm{sp},\ r\ne\pm1,\\
--   (1,r/(1+r)),&\beta=\mathrm{ns},\ r\ne\pm1.
--   \end{cases}
--   $$
--   Here the split ratio is read in its base-field preimage. More precisely, the coordinate map preserves the original input bit code, and the complete output code—including both character labels and the conversion to unit arguments—is exactly the mission's existing argument-preparation code.
--
--   This supplies algebraic correctness for compiling the argument preparation using base-field arithmetic. It covers both odd characteristic and characteristic two.
-- source:
--   C. Bruinsma, P. M. Posta, J. Stokvis, D. Grinko, M. Ozols, Quantum Fourier transform toolbox, https://arxiv.org/html/2608.28573v2, §6, polynomial-basis field models; §6.5.1, Definition 6.17, equations (136)–(137); §6.5.3, Lemma 6.29. The coefficient recipe is a derived implementation of the specified ratios, obtained from the quadratic defining-polynomial relation, rather than a separately numbered formula in the paper.

import Definitions.hex_e8.hex_90.Def_GL2QFT_Circuits_BranchOutputProgram
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.BranchOutputProgram

theorem GL2QFT.Circuits.branchOutputProgram_correct (D : FieldData) (hq : 2 < D.q)
    (x : D.Lab × BranchSrc D) :
    inputCode D (coordinates D x)=gammaFq2BranchCode D x ∧
    outputCode D (coordinates D x)=BranchOutputOperands.code D x := by sorry
