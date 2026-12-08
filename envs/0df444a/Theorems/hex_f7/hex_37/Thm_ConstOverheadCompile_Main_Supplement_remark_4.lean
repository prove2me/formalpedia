-- Prove2me | Theorems.hex_f7.hex_37.Thm_ConstOverheadCompile_Main_Supplement_remark_4
-- name    : ConstOverheadCompile.Main.Supplement.remark_4
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-06T20:40:45.20201+00:00
-- url     : https://prove2.me/theorems/f73756db-44d7-51a0-b4e3-749f658eead1
-- title:
--   Remark 4 — simultaneous total gate and sharp T-count bounds for dyadic compilation
-- statement:
--   Fix any positive error schedule ε(G) for which log(1/min{ε(G),1}) = o(G). One absolute constant C works for all schedules. For each schedule there is a single g(G) = o(G), uniform over data width and input circuit. For every adaptive dyadic circuit with at most G unitary gates per branch, one adaptive compiled circuit uses at most C(G + log(1/min{ε(G),1})) elementary gates and at most 8G + g(G) T gates on each branch. Its error in the full diamond norm is at most ε(G).
--
--   The compiled gate alphabet is H, S, CNOT, T. S counts as one elementary gate and zero T gates in this model. Expanding each S as T² costs at most a factor of two in total gates over the alphabet of Theorem 2. The sharp T-count charges Cliffords at zero cost. The total-gate and T-count bounds apply to the same implementation with the same ancillas. The joint bound follows by using the sharper stopping rule of Remark 4 in the algorithm of Theorem 2. Remark 5 supplies adaptive inputs. Outside the sharp-count regime, Theorem 2 already implies the general O(G + log(1/ε)) T-count upper bound.
-- source:
--   Chenyi Zhang, Xinyu Tan, Robin Kothari, David Gosset and Craig Gidney, Quantum circuit compilation with constant overhead, STOC 2027 submission 397, SHA-256 b848604016de1821f5f693c59f328e0b2a9e535bca0b37bb664e6f40dbe3681f. Theorem 2 on pp. 2–3, Eq. (15) and Remark 4 on pp. 7–8, Remark 5 on p. 8, and the four-T gadget on p. 18.

import Mathlib
import Definitions.hex_a2.hex_9e.Def_ConstOverheadCompile_Main_GateSets
import Definitions.hex_9c.hex_e3.Def_ConstOverheadCompile_Main_AdaptiveCircuit
import Definitions.hex_d5.hex_8b.Def_ConstOverheadCompile_Main_Supplement_TCount
import Definitions.hex_47.hex_d7.Def_ConstOverheadCompile_Main_Supplement_PhaseGradient

namespace ConstOverheadCompile.Main.Supplement

open QAlgorithms ConstOverheadCompile.Main

/-- Remark 4, pp.7–8. The same compiled circuit has Theorem 2's total gate bound and the
8G+o(G) worst-case T-count in the subexponential-precision regime. The total-gate constant is
absolute. The sublinear remainder may depend on the chosen accuracy schedule. -/
theorem remark_4 :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℕ → ℝ, (∀ G, 0 < ε G) →
      (fun G : ℕ => Real.log (1 / min (ε G) 1)) =o[Filter.atTop] (fun G : ℕ => (G : ℝ)) →
      ∃ g : ℕ → ℝ, g =o[Filter.atTop] (fun G : ℕ => (G : ℝ)) ∧
        ∀ (n G : ℕ) (A : AdaptiveCircuit dyadicGates n), A.maxGates ≤ G →
          ∃ (a : ℕ) (A' : AdaptiveCircuit CliffordTS (n + a)),
            (A'.maxGates : ℝ) ≤ C * ((G : ℝ) + Real.log (1 / min (ε G) 1)) ∧
            (A'.maxCountIn {tGate} : ℝ) ≤ 8 * (G : ℝ) + g G ∧
            DiamondClose A'.dataChannelRef A.channelRef (ε G) := by sorry

end ConstOverheadCompile.Main.Supplement
