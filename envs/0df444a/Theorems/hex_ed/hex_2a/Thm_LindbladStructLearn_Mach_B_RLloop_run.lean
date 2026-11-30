-- Prove2me | Theorems.hex_ed.hex_2a.Thm_LindbladStructLearn_Mach_B_RLloop_run
-- name    : LindbladStructLearn.Mach.B.RLloop_run
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:42:46.692803+00:00
-- url     : https://prove2.me/theorems/ed2a5bca-9fc5-49e9-a01a-f750ec65a58d
-- title:
--   Record loop: one cluster search per active record
-- statement:
--   The record loop of `ROUND18` runs, for each of the $K$ records with nonzero factor, the cluster search and writes the estimate $\hat F$ of that record to the buffer `FH`; inactive records get $0$. It terminates within $K(\mathrm{DFScost}+4k+34)+1$ steps and changes only its scratch pointers, registers and memory.
--
--   **Formalization Note** This is an auxiliary lemma in the machine-level verification of the learner `prog18 k` of Supplement Theorem 5.18, defined in `Definitions.Def_LindbladStructLearn_Learner18` (which builds on `Learner13` and `Learner55`). States are configurations `MState` of the learner's machine (pointer registers `ptrs`, real registers `regs`, real memory `mem`, integer memory `intMem`). `Runs st s Q c` means that the structured statement `st`, run from `s`, terminates within `c` steps in a state satisfying `Q`; `DetRun P m s u` means that program `P` moves deterministically from `s` to `u` in `m` steps.
-- source:
--   Lewis–Tang–Wright, Learning the structure of open quantum systems, arXiv:2606.30358, Supplement Theorem 5.18 and its proof (Section 5.5, Lemma 5.19, eqs. (5.190)–(5.199)), Algorithm 5 (p.46), Theorem 5.11: machine-level verification of the Gibbs-state learner

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18

open scoped ComplexOrder BigOperators Matrix ENNReal NNReal

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
theorem RLloop_run (t1 : MState) (n k K d m : ℕ) (β : ℝ) (im0 : ℤ → ℤ) (mem0 : ℤ → ℝ)
    (p SC SB LST LCb NLb FH W STK : ℤ) (hc : RCtx n k K d m im0 mem0 p SC SB LST LCb NLb FH W STK)
    (hI : degOK n k K d im0 mem0 p → IdxOK n k K d im0 mem0 p SC SB LST t1.intMem)
    (hlo : ∀ a < SC, t1.intMem a = im0 a) (hmem : ∀ a < FH, t1.core.mem a = mem0 a)
    (h10 : t1.core.ptrs 10 = 0) (h11 : t1.core.ptrs 11 = 1) (h14 : t1.core.ptrs 14 = K)
    (h18 : t1.core.ptrs 18 = 3 * k + 3) (h45 : t1.core.ptrs 45 = 2) (h46 : t1.core.ptrs 46 = k)
    (h47 : t1.core.ptrs 47 = 4) (h701 : t1.core.ptrs 701 = SC) (h702 : t1.core.ptrs 702 = SB)
    (h703 : t1.core.ptrs 703 = m) (h704 : t1.core.ptrs 704 = frameS k d m) (h705 : t1.core.ptrs 705 = STK)
    (h706 : t1.core.ptrs 706 = W) (h707 : t1.core.ptrs 707 = LCb) (h708 : t1.core.ptrs 708 = NLb)
    (h712 : t1.core.ptrs 712 = 3 + m) (h713 : t1.core.ptrs 713 = 3 + m + capB k d m)
    (h871 : t1.core.ptrs 871 = recA k p 0) (h872 : t1.core.ptrs 872 = -2) (h884 : t1.core.ptrs 884 = FH)
    (h870 : t1.core.ptrs 870 = 0) (h830 : t1.core.ptrs 830 = if degOK n k K d im0 mem0 p then 0 else 1)
    (r850 : t1.core.regs 850 = β / 2) (r851 : t1.core.regs 851 = β) (r852 : t1.core.regs 852 = 4)
    (r899 : t1.core.regs 899 = 0) :
    Runs (.loop 14 870 RB1R) t1 (fun u => (∀ jr < K, cAt u.core.mem (FH + 2 * jr) = expR18 n k K d m im0 mem0 p β jr) ∧
      (∀ a < FH, u.core.mem a = mem0 a) ∧ (∀ a < LCb, u.intMem a = t1.intMem a) ∧
      (∀ x, x ∉ RLp18 → u.core.ptrs x = t1.core.ptrs x) ∧ (∀ r, r ∉ RLr18 → u.core.regs r = t1.core.regs r))
      (K * (DFScost k d m + k * 4 + 32 + 2) + 1) := by sorry
end LindbladStructLearn.Mach.B
