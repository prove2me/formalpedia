-- Prove2me | Theorems.hex_f8.hex_45.Thm_LindbladStructLearn_Mach_B_prob_main18
-- name    : LindbladStructLearn.Mach.B.prob_main18
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:18:04.37454+00:00
-- url     : https://prove2.me/theorems/f8453bc0-f683-598f-9757-0b06cbcd2bc8
-- title:
--   Success probability of the 5.18 learner
-- statement:
--   Under the hypotheses of Theorem 5.18 (with $0<\varepsilon<1$), if $N\ge N_{\mathrm{tot}}$ then with probability at least $1-\delta$ the learner run on copies of $\rho_\beta$ halts within $N$ steps with output $\hat\lambda$ satisfying $|\hat\lambda_Q-\lambda_Q|\le\varepsilon$ for every $k$-local $Q$.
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
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13 LindbladStructLearn.Mach.A1
open LindbladStructLearn.Gibbs
open Classical in
theorem prob_main18 {n : ℕ} {k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (d : ℕ) (β ε δ : ℝ) (hβ0 : 0 < β)
    (hβ : β ≤ 1 / (1000 * Real.exp 6 * (2 * (k : ℝ) * d + 1) ^ 8)) (hε : 0 < ε) (hε1 : ε < 1)
    (hδ : 0 < δ) (hδ1 : δ < 1) (lam : HIdx n k → ℂ) (hinf : ∀ P, ‖lam P‖ ≤ 1) (hdeg : deg (hamVec lam) ≤ d)
    (hΦ : IsChannel (gibbsChannel β lam)) (N : ℕ) (hNt : Ntot18 k n d β ε δ ≤ N) :
    1 - ENNReal.ofReal δ ≤ mass (prog18 k) n (fun _ => gibbsChannel β lam) N (s18 n d β ε δ)
      (fun s => Halted s ∧ ∀ Q : HIdx n k, ‖decode n k s (Q.1, 0) - lam Q‖ ≤ ε) := by sorry
end LindbladStructLearn.Mach.B
