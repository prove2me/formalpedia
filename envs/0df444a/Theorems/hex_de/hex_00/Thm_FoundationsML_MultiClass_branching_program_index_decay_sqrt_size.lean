-- Prove2me | Theorems.hex_de.hex_00.Thm_FoundationsML_MultiClass_branching_program_index_decay_sqrt_size
-- name    : FoundationsML.MultiClass.branching_program_index_decay_sqrt_size
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:41:54.195241+00:00
-- url     : https://prove2.me/theorems/de003924-3aaf-523f-8d4d-b652749317f4
-- title:
--   Branching-program boosting: $I(T_j)\le e^{b\gamma^2/18-\gamma\sqrt{|T_j|-1}/3}$ (Mansour–McAllester, Lemmas 6-7, Thm. 8)
-- statement:
--   This is the quantitative chain of Lemmas 6 and 7 and Theorem 8 of Mansour and McAllester, *Boosting Using Branching Programs* (COLT 2000), stated with explicit constants. Under the $\gamma$-weak index reduction hypothesis, the index of the greedily grown branching program decays exponentially in the square root of its size.
--
--   Let $0<\gamma\le1$. Consider a run of the algorithm with levels $T_0,T_1,\dots$, where $J_j=I(T_j)\in(0,1]$ is the index of level $j$, $N_j=|T_0|+w_1+\dots$ bounds the number of nodes ($N_0=1$, $N_{j+1}\le N_j+w_{j+1}$), and $w_{j+1}$ is the width of level $j+1$. At each level the algorithm uses a $(\theta_j,\varepsilon)$-net with $\varepsilon=\gamma/3$ and $\theta_j=\gamma J_j/6$, so that Lemmas 4 and 5 give
--   $$
--   w_{j+1}\le4+\frac{3\ln(1/\theta_j)}{\varepsilon},\qquad J_{j+1}\le(1+\varepsilon)(1-\gamma)J_j+\theta_j .
--   $$
--   Write $L_j=\ln(1/J_j)$, $c=4+\frac9\gamma\ln\frac6\gamma$ and $b=\max\bigl(0,\frac2\gamma(c-\frac94)\bigr)$. Then for all $j$:
--   1. (Lemma 6) $J_{j+1}\le(1-\gamma/2)\,J_j$;
--   2. (Lemma 6) $w_{j+1}\le\frac9\gamma L_j+c$;
--   3. (Lemma 7) $N_j\le\frac9{\gamma^2}L_j^2+b\,L_j+1$;
--   4. (Theorem 8)
--   $$
--   J_j\le\exp\Bigl(\frac{b\gamma^2}{18}-\frac\gamma3\sqrt{N_j-1}\Bigr),
--   $$
--   that is, $I(T)\le e^{-\Omega(\gamma\sqrt{|T|})}$.
--
--   Since the training error is at most the index, the training error of a branching program decays like $e^{-\Omega(\gamma\sqrt{|T|})}$. For top-down decision trees the decay is only polynomial in $|T|$, so branching programs are exponentially more efficient boosters.
--
--   **Formalization Note** The algorithm's run is modeled by the sequences $J,N,w$ and the per-level guarantees of Lemmas 4 and 5. The constant $b$ is any admissible choice satisfying the requirement $\gamma b/2\ge c-9/4$ of the induction. $\sqrt{\cdot}$ is Lean's `Real.sqrt`, which is $0$ on negative arguments.
-- source:
--   Mansour and McAllester, Boosting Using Branching Programs, COLT 2000, pp. 220-224, https://www.learningtheory.org/colt2000/papers/MansourMcAllester2.pdf, Lemma 6, Lemma 7 and Theorem 8, p. 223 (explicit constants)

import Mathlib

namespace FoundationsML.MultiClass

theorem branching_program_index_decay_sqrt_size (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (J N w : ℕ → ℝ)
    (hJ0 : ∀ j, 0 < J j) (hJ1 : ∀ j, J j ≤ 1) (hN0 : N 0 = 1)
    (hN : ∀ j, N (j + 1) ≤ N j + w (j + 1))
    (hw : ∀ j, w (j + 1) ≤ 4 + 3 * Real.log (1 / (γ * J j / 6)) / (γ / 3))
    (hstep : ∀ j, J (j + 1) ≤ (1 + γ / 3) * (1 - γ) * J j + γ * J j / 6) :
    let c : ℝ := 4 + 9 / γ * Real.log (6 / γ)
    let b : ℝ := max 0 (2 / γ * (c - 9 / 4))
    (∀ j, J (j + 1) ≤ (1 - γ / 2) * J j) ∧
    (∀ j, w (j + 1) ≤ 9 / γ * Real.log (1 / J j) + c) ∧
    (∀ j, N j ≤ 9 / γ ^ 2 * Real.log (1 / J j) ^ 2 + b * Real.log (1 / J j) + 1) ∧
    (∀ j, J j ≤ Real.exp (b * γ ^ 2 / 18 - γ * Real.sqrt (N j - 1) / 3)) := by sorry

end FoundationsML.MultiClass
