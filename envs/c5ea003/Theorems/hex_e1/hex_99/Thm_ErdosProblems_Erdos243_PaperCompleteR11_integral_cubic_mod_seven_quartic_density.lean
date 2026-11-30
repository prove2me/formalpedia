-- Prove2me | Theorems.hex_e1.hex_99.Thm_ErdosProblems_Erdos243_PaperCompleteR11_integral_cubic_mod_seven_quartic_density
-- name    : ErdosProblems.Erdos243.PaperCompleteR11.integral_cubic_mod_seven_quartic_density
-- status  : Proved
-- author  : @willcook
-- created : 2026-09-25T00:02:23.6779+00:00
-- url     : https://prove2.me/theorems/e199f1dc-05fd-4433-bdbf-ad5c043cb043
-- title:
--   Lean source theorem: integral_cubic_mod_seven_quartic_density
-- statement:
--   For integer sequences obeying the recurrence from T, if m is nonzero modulo 7 and c/m modulo 7 is one of 1, 3, 4 or 6, disagreements with m times the rising binomial coefficient plus c have lower density at least 1/7.
-- source:
--   Lean source (Apache-2.0): https://github.com/wcook04/plectis-erdos-lean/blob/4fe59e0191169606942baae0949365070b7f419c/ErdosProblems/Erdos243/PaperCompleteR11/CubicQuarticCertificates.lean#L51-L64
--   Related paper by Will Cook (CC-BY-4.0): https://github.com/wcook04/plectis-erdos/blob/6917e15ec4abc2623512254da93221e446eeb707/paper/243/erdos-243-reciprocal-tail-rigidity.tex#L1-L58
--   Paper's AI-assistance disclosure: https://github.com/wcook04/plectis-erdos/blob/6917e15ec4abc2623512254da93221e446eeb707/paper/paper-house-style.sty#L180-L188
--   Original Erdős problem and Koizumi prior work are distinguished in the paper: https://github.com/wcook04/plectis-erdos/blob/6917e15ec4abc2623512254da93221e446eeb707/paper/243/erdos-243-reciprocal-tail-rigidity.tex#L57-L110

import Definitions.hex_32.hex_ce.Def_ErdosProblems_Erdos243_PaperCompleteR9_PolynomialCorrections
import Definitions.hex_92.hex_56.Def_ErdosProblems_Erdos243_PaperCompleteR11_WindowIncidence
import Definitions.hex_12.hex_a1.Def_ErdosProblems_Erdos243_PaperCompleteR11_CubicIntegralNormalisation
import Definitions.hex_25.hex_a9.Def_ErdosProblems_Erdos243_PaperCompleteR11_CubicQuarticWindows
import Definitions.hex_e0.hex_4f.Def_ErdosProblems_Erdos243_PaperCompleteR11_CubicQuarticCertificates
import Mathlib
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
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
import Mathlib.Tactic
import Mathlib.Tactic.Ring

attribute [local instance] ErdosProblems.Erdos243.PaperCompleteR11.instFactPrimeOfNatNat_erdosProblems_1
   
                                           

                                                                            
                                                                          
                                                                             
                                                                        
  

open ErdosProblems.Erdos243.PaperCompleteR11

theorem ErdosProblems.Erdos243.PaperCompleteR11.integral_cubic_mod_seven_quartic_density
    (a u v : ℕ → ℤ) (m c : ℤ) (T : ℕ)
    (hnum : ∀ j, T ≤ j → u (j + 1) + v j = a j * u j)
    (hden : ∀ j, T ≤ j → v (j + 1) = a j * v j)
    (hm : (m : ZMod 7) ≠ 0)
    (hρ : (c : ZMod 7) / (m : ZMod 7) = 1 ∨
      (c : ZMod 7) / (m : ZMod 7) = 3 ∨
      (c : ZMod 7) / (m : ZMod 7) = 4 ∨
      (c : ZMod 7) / (m : ZMod 7) = 6) :
    LowerDensityAtLeast {n : ℕ | u n ≠ m * risingBinomial n + c} (1 / 7) := by sorry
