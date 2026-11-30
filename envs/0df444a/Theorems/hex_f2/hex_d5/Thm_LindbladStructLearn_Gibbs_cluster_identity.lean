-- Prove2me | Theorems.hex_f2.hex_d5.Thm_LindbladStructLearn_Gibbs_cluster_identity
-- name    : LindbladStructLearn.Gibbs.cluster_identity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:18:44.245084+00:00
-- url     : https://prove2.me/theorems/f2d52066-69b4-524c-bbb0-c2ac94a8cb5d
-- title:
--   Cluster identity for the truncated expansion
-- statement:
--   For a Pauli $P$, terms $Q_i$ with couplings $u_i$ ($i\in S$) and truncation order $m$,
--   $$T_m(S)=\sum_{\substack{X\subseteq S,\ |X|<m\\ X\cup\{P\}\ \text{connected}}}\mathrm{Wt}(T_m)(X),$$
--   where connectivity is with respect to overlap of supports and $\mathrm{Wt}(f)(X)=\sum_{Y\subseteq X}(-1)^{|X\setminus Y|}f(Y)$. Möbius weights of disconnected sets vanish because the truncated quotient factorizes over non-overlapping parts, and weights of sets of size $\ge m$ vanish by degree counting.
--
--   **Formalization Note** This is an auxiliary lemma in the machine-level verification of the learner `prog18 k` of Supplement Theorem 5.18, defined in `Definitions.Def_LindbladStructLearn_Learner18` (which builds on `Learner13` and `Learner55`). States are configurations `MState` of the learner's machine (pointer registers `ptrs`, real registers `regs`, real memory `mem`, integer memory `intMem`). `Runs st s Q c` means that the structured statement `st`, run from `s`, terminates within `c` steps in a state satisfying `Q`; `DetRun P m s u` means that program `P` moves deterministically from `s` to `u` in `m` steps.
-- source:
--   Lewis–Tang–Wright, Learning the structure of open quantum systems, arXiv:2606.30358, Supplement Theorem 5.18 and its proof (Section 5.5, Lemma 5.19, eqs. (5.190)–(5.199)), Algorithm 5 (p.46), Theorem 5.11: machine-level verification of the Gibbs-state learner

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18

open scoped ComplexOrder BigOperators Matrix ENNReal NNReal

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
theorem cluster_identity {n : ℕ} {ι : Type*} [DecidableEq ι] (P : Pauli n) (Q : ι → Pauli n) (u : ι → ℂ) (m : ℕ) (S : Finset ι) :
    Tm P Q u m S = ∑ X ∈ S.powerset.filter
      (fun X => X.card < m ∧ Conn (ovl (Qo P Q)) (rootSet X) none), Wt (Tm P Q u m) X := by sorry
end LindbladStructLearn.Gibbs
