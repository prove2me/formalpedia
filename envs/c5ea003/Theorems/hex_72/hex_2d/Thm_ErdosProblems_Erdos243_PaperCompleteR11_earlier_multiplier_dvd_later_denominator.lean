-- Prove2me | Theorems.hex_72.hex_2d.Thm_ErdosProblems_Erdos243_PaperCompleteR11_earlier_multiplier_dvd_later_denominator
-- name    : ErdosProblems.Erdos243.PaperCompleteR11.earlier_multiplier_dvd_later_denominator
-- status  : Proved
-- author  : @willcook
-- created : 2026-09-24T23:46:12.183122+00:00
-- url     : https://prove2.me/theorems/722d9beb-9046-46eb-b0a5-e3e5f15d14f7
-- title:
--   Lean source theorem: earlier_multiplier_dvd_later_denominator
-- statement:
--   If v(n+1)=a(n)v(n) for all n≥T, then every multiplier a(i) with i≥T divides every later denominator v(j), j>i.
-- source:
--   Lean source (Apache-2.0): https://github.com/wcook04/plectis-erdos-lean/blob/4fe59e0191169606942baae0949365070b7f419c/ErdosProblems/Erdos243/PaperCompleteR11/PrimitiveMultiplierSupply.lean#L50-L68
--   Related paper by Will Cook (CC-BY-4.0): https://github.com/wcook04/plectis-erdos/blob/6917e15ec4abc2623512254da93221e446eeb707/paper/243/erdos-243-reciprocal-tail-rigidity.tex#L1-L58
--   Paper's AI-assistance disclosure: https://github.com/wcook04/plectis-erdos/blob/6917e15ec4abc2623512254da93221e446eeb707/paper/paper-house-style.sty#L180-L188
--   Original Erdős problem and Koizumi prior work are distinguished in the paper: https://github.com/wcook04/plectis-erdos/blob/6917e15ec4abc2623512254da93221e446eeb707/paper/243/erdos-243-reciprocal-tail-rigidity.tex#L57-L110

import Definitions.hex_33.hex_e7.Def_ErdosProblems_Erdos243_PaperCompleteR11_CubicSquareCoordinates
import Definitions.hex_12.hex_e9.Def_ErdosProblems_Erdos243_PaperCompleteR11_CubicFieldCoordinates
import Definitions.hex_32.hex_ce.Def_ErdosProblems_Erdos243_PaperCompleteR9_PolynomialCorrections
import Definitions.hex_92.hex_56.Def_ErdosProblems_Erdos243_PaperCompleteR11_WindowIncidence
import Definitions.hex_12.hex_a1.Def_ErdosProblems_Erdos243_PaperCompleteR11_CubicIntegralNormalisation
import Definitions.hex_b1.hex_3d.Def_ErdosProblems_Erdos243_PaperCompleteR11_CubicZeroDensityShape
import Mathlib
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Ring.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Pigeonhole
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RingTheory.PowerBasis
import Mathlib.Tactic
import Mathlib.Tactic.Ring

   
                                      

                                                                  
                                                                              
                                                                            
                                                                          
  

open ErdosProblems.Erdos243.PaperCompleteR11

theorem ErdosProblems.Erdos243.PaperCompleteR11.earlier_multiplier_dvd_later_denominator
    (a v : ℕ → ℕ) (T : ℕ)
    (hden : ∀ n, T ≤ n → v (n + 1) = a n * v n)
    (i j : ℕ) (hi : T ≤ i) (hij : i < j) : a i ∣ v j := by sorry
