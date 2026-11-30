-- Prove2me | Theorems.hex_f9.hex_47.Thm_MazurProof_N13SpecialInfinityGraphDivisor_degreeTwo_splits
-- name    : MazurProof.N13SpecialInfinityGraphDivisor.degreeTwo_splits
-- status  : Proved
-- author  : @xuanji
-- created : 2026-10-09T08:22:18.870157+00:00
-- url     : https://prove2.me/theorems/f9479940-9e99-4ffa-b9fa-5feca6580539
-- title:
--   Mazur 13 port: degreeTwo_splits
-- statement:
--   Every monic quadratic graph satisfying the special infinity curve equation splits over `F₂`.
--
--   This lemma is one step of a machine-checked proof that the genus-two curve $$Y^2 = X^6+4X^5+6X^4+2X^3+X^2+2X+1$$ (a model of $X_1(13)$) has no rational affine points other than the cusps $X\in\{0,-1\}$, which gives the case $N=13$ of Mazur's torsion theorem. The proof is Xiang Huang's Lean development, ported to this Mathlib and split into one node per large lemma; definitions live in the layered entries `MazurN13_L0`, `MazurN13_L1`, ….
-- source:
--   Xiang Huang, FLT fork, https://github.com/xiangyazi24/FLT/blob/51bbb4f/FLT/Assumptions/MazurProof/N13SpecialInfinityGraphDivisor.lean#L67

import Mathlib
import Definitions.hex_17.hex_d4.Def_MazurN13_L4

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MazurProof MazurProof.N13SpecialInfinityGraphDivisor
open Polynomial
open scoped Sym2
attribute [local instance] MazurProof.N13SpecialInfinityGraphDivisor.instFactPrimeOfNatNat_fLT

theorem MazurProof.N13SpecialInfinityGraphDivisor.degreeTwo_splits (D : SemiMumford) (hdeg : D.u.natDegree = 2) : D.u.Splits := by sorry
