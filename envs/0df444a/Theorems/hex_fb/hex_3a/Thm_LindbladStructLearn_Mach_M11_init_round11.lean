-- Prove2me | Theorems.hex_fb.hex_3a.Thm_LindbladStructLearn_Mach_M11_init_round11
-- name    : LindbladStructLearn.Mach.M11.init_round11
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:53:42.95918+00:00
-- url     : https://prove2.me/theorems/fb3ad7c6-17bd-4f8d-aacf-94593e3f47be
-- title:
--   Entering the refinement loop establishes the invariant at round $0$
-- statement:
--   The program runs on the log-cost RAM model of the mission: a state $s$ has integer pointer registers $s.\mathrm{ptrs}$, real registers, an integer memory $s.\mathrm{intMem}$ and a real memory $s.\mathrm{mem}$; complex numbers are stored in two consecutive real cells ($\mathrm{rdC}$ reads them). `Exec2 S s s' m` means that the straight-line/loop statement $S$ runs from $s$ to $s'$ in $m$ steps, and `Runs S s Φ m` means it terminates within $m$ steps in a state satisfying $\Phi$. The context `UCtx k n p t s` records the invariant register contents during the update phase: the problem constants $n,k$, the record base pointer $p$, the time $t$, the lookup tables and the integer record memory (`RecMem`).
--
--   Let $H$ be the state after Phase I (`SInv`), with parameters $\eta=\eta_{11}(k,g,\varepsilon,d)$ and $T=T_{11}(g,\varepsilon)=\lceil\log_2(g/\varepsilon)\rceil$ in the parameter record, and with the Phase I data in the records equal to $\ell\in\mathbb C^{\mathrm{Idx}(n,k)}$. Then `prog11 k` runs from the initialization block for at most $\mathrm{initCost11}+1$ steps to a state $V$ satisfying the loop invariant `DInv11` at round $0$ with estimate $x^{(0)}=0$ and durations those of $H$.
--
--   This is the base case of the induction over the rounds of Algorithm 4.
--
--   **Formalization Note** This lemma is one step of the machine-level proof of Theorem 1.1 for the program `prog11 k`, which implements Algorithm 4 with the rooted-Ursell error map `FKhat`. The machine model (`MState`, `Exec2`, `Runs`, `DetRun`, `Reach`, `mass`, `wexp`), the program and its memory layout (record addresses `recA`, scratch cells `scC`, mask buffer `mbC`, backup cells `bkC`) and the specification functions are defined in `Definitions.Def_LindbladStructLearn_Learner11` and the definition files it imports. Throughout, a record index $j<K=K_c(k,n)$ enumerates digit vectors $D_j$ (`Dseq`) that encode Pauli pairs $Q_j=$ `pairOf` $D_j$ of support size at most $k$; `isIdxD` singles out the records that encode an index pair ($Q_{j,1}\neq I$).
-- source:
--   Lewis–Tang–Wright, Learning the structure of open quantum systems, arXiv:2606.30358, Theorem 1.1 and Algorithm 4 (Section 5), implemented on the mission's log-cost RAM model; corrected via the rooted Ursell transform (see the mission discussion)

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Definitions.hex_d5.hex_8d.Def_LindbladStructLearn_Urs
import Definitions.hex_e6.hex_1f.Def_LindbladStructLearn_Learner11

open scoped ComplexOrder BigOperators Matrix ENNReal NNReal

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec LindbladStructLearn.Mach.S13
theorem init_round11 {n : ℕ} {k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (Prm : RParams) (g ε : ℝ) (d : ℕ) (hd : 1 ≤ d)
    (el : Idx n k → ℂ) (H : MState) (hS : SInv n k Prm H) (hη : Prm.eta = eta11 k g ε d)
    (hT : Prm.T = (T11 g ε : ℤ))
    (hel : ∀ jr < Kc k n, ∀ h : isIdxD k (Dseq k n jr), elOf k (H.core.ptrs 12) H jr = el (idxOf hn jr h)) :
    ∃ m V, DetRun (prog11 k) m (resume (aI11 k) H) V ∧ m ≤ initCost11 k n (Kc k n) (T11 g ε) + 1 ∧
      DInv11 hn Prm g d el H.durations 0 (0 : Idx n k → ℂ) V := by sorry
end LindbladStructLearn.Mach.M11
