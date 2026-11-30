-- Prove2me | Theorems.hex_eb.hex_cb.Thm_OAI_TwoWayComplementation_deterministic_rate
-- name    : OAI.TwoWayComplementation.deterministic_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-16T04:02:55.584997+00:00
-- url     : https://prove2.me/theorems/ebcb64e2-43d0-4e8e-abfe-418998141b66
-- title:
--   Converting the bound $2^{\lfloor (n-4)/31\rfloor}\le 4(s+1)^2$ into $s\ge\frac12\cdot 2^{\lfloor (n-4)/127\rfloor}$
-- statement:
--   Let $n$ and $s$ be natural numbers with $n\ge 131$, and write $\lfloor x\rfloor$ for the integer part of a real number $x\ge0$. If
--
--   $$
--   2^{\lfloor (n-4)/31\rfloor}\le 4\,(s+1)^2,
--   $$
--
--   then
--
--   $$
--   \frac12\cdot 2^{\lfloor (n-4)/127\rfloor}\le s .
--   $$
--
--   This is a purely arithmetic conversion between two exponential scales. For two-way automata over the alphabet of all binary relations on $h=n-2$ points, a two-way deterministic automaton with $s$ states that accepts exactly the words whose relational product is nonempty, under the acceptance convention that allows runs of length zero, satisfies a bound of the form $2^{\lfloor (h-2)/31\rfloor}\le 4(s+1)^2$, and $h-2=n-4$. The lemma turns this bound on $(s+1)^2$ into a lower bound on $s$ itself, on the same scale $2^{\lfloor (n-4)/127\rfloor}$ as the lower bound for complementing $n$-state two-way nondeterministic automata, so that both bounds can be stated for one family of automata. The slower rate $1/127$ in place of $1/31$ is what absorbs the square, since $4\cdot 31\le 127$.
--
--   **Formalization Note** Here `n - 4` is natural-number subtraction (it does not truncate because $n\ge131$) and `/` is natural-number division, i.e. the floor. The hypothesis is an inequality between natural numbers and the conclusion an inequality between real numbers, so $\frac12\cdot 2^{\lfloor (n-4)/127\rfloor}$ is not rounded.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/TwoWayAutomata/DeterministicBound.lean#L28-L51

import Mathlib
import Definitions.hex_e7.hex_c1.Def_TwoWayDeterminization
import Definitions.hex_07.hex_47.Def_OAI_Combinatorics_Automata_Model
import Definitions.hex_04.hex_2f.Def_OAI_Combinatorics_Automata_Wiring
import Definitions.hex_14.hex_a3.Def_OAI_Combinatorics_Automata_Cells
import Definitions.hex_e5.hex_e7.Def_OAI_Combinatorics_Automata_Tours
import Definitions.hex_ae.hex_e0.Def_OAI_Combinatorics_Automata_Normalization
import Definitions.hex_54.hex_dc.Def_OAI_Combinatorics_Automata_Network
import Definitions.hex_b4.hex_be.Def_OAI_Combinatorics_Automata_Rank
import Definitions.hex_36.hex_b6.Def_OAI_Combinatorics_Automata_Diagram
import Definitions.hex_66.hex_c8.Def_OAI_Combinatorics_Automata_Diagrams
import Definitions.hex_b4.hex_ee.Def_OAI_Combinatorics_Automata_Corners
import Definitions.hex_3c.hex_19.Def_OAI_Combinatorics_Automata_Relations
import Definitions.hex_d5.hex_e2.Def_OAI_Combinatorics_Automata_RankLoss
import Definitions.hex_4c.hex_1a.Def_OAI_Combinatorics_Automata_Recognition
import Definitions.hex_63.hex_df.Def_OAI_Combinatorics_Automata_PathNFA
import Definitions.hex_36.hex_a5.Def_OAI_Combinatorics_TwoWayAutomata_Relations__TwoWayDeterminization
import Definitions.hex_dd.hex_a5.Def_OAI_Combinatorics_TwoWayAutomata_Diagram__TwoWayDeterminization
import Definitions.hex_c4.hex_ba.Def_OAI_Combinatorics_TwoWayAutomata_Classes__TwoWayDeterminization
import Definitions.hex_5d.hex_12.Def_OAI_Combinatorics_TwoWayAutomata_Corners__TwoWayDeterminization
import Definitions.hex_f3.hex_69.Def_OAI_Combinatorics_TwoWayAutomata_RelationMonoid__TwoWayDeterminization
import Definitions.hex_a1.hex_ee.Def_OAI_Combinatorics_TwoWayAutomata_Amplification__TwoWayDeterminization
import Definitions.hex_95.hex_7e.Def_OAI_Combinatorics_TwoWayAutomata_Normalization__TwoWayDeterminization
import Definitions.hex_f0.hex_4e.Def_OAI_Combinatorics_TwoWayAutomata_Source__TwoWayDeterminization
import Definitions.hex_97.hex_88.Def_OAI_Combinatorics_TwoWayAutomata_Network__TwoWayDeterminization
import Definitions.hex_8c.hex_3c.Def_OAI_Combinatorics_TwoWayAutomata_Chain__TwoWayDeterminization
import Definitions.hex_6a.hex_bf.Def_OAI_Combinatorics_TwoWayAutomata_Tape__TwoWayDeterminization
import Definitions.hex_16.hex_03.Def_OAI_Combinatorics_TwoWayAutomata_Main
import Definitions.hex_0a.hex_35.Def_OAI_Combinatorics_TwoWayAutomata_RelationBridge
import Definitions.hex_40.hex_a3.Def_OAI_Combinatorics_TwoWayAutomata_TransitionBridge

open OAI OAI.TwoWayComplementation

theorem OAI.TwoWayComplementation.deterministic_rate (n s : ℕ) (hn : 131 ≤ n)
    (hb : 2 ^ ((n - 4) / 31) ≤ 4 * (s + 1) ^ 2) :
    (1 / 2 : ℝ) * 2 ^ ((n - 4) / 127) ≤ (s : ℝ) := by sorry
