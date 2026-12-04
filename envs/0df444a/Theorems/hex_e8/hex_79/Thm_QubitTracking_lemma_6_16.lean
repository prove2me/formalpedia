-- Prove2me | Theorems.hex_e8.hex_79.Thm_QubitTracking_lemma_6_16
-- name    : QubitTracking.lemma_6_16
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T13:51:06.601847+00:00
-- url     : https://prove2.me/theorems/e879a828-eaf2-5442-aec7-bc948e3071c0
-- title:
--   Lemma 6.16 with m_1 >= 1 — in the decision game the two BeforeSplit states for b_0 = 0, 1 are nearly orthogonal
-- statement:
--   Let $n(\lambda)\ge\lambda$, $n_e(\lambda)$, $m_1(\lambda)$ be polynomially bounded with $m_1(\lambda)\ge 1$ for $\lambda\ge1$, and let $\mathcal A$ be an efficient adversary in the multi-stage decision monogamy-of-entanglement game (Definition 6.1 with $m_0=1$) whose non-abort probability is at least an inverse polynomial. Let $|\psi^{\mathsf{sk}}_{x,b}\rangle$ be the normalized state of $\mathbf{LMR}$ at `BeforeSplit` for secret key $\mathsf{sk}$, anchor value $x$ and stage value $b_0=b$, and let $\varepsilon(\lambda)$ be the losing probability conditioned on not aborting. Then there is a negligible $\nu$ such that
--   $$\mathbb E_{\mathsf{sk},x}\Big[\big|\langle\psi^{\mathsf{sk}}_{x,0}|\psi^{\mathsf{sk}}_{x,1}\rangle\big|^2\Big]\le 4\varepsilon(\lambda)+\nu(\lambda),$$
--   the expectation weighted by $|\alpha_{\mathsf{sk},x}|^2$, the weight of $(\mathsf{sk},x)$ in the state conditioned on not aborting.
--
--   The paper states on p. 43: "We have, $\mathbb E_{\mathsf{sk},x}\big[|\langle\psi^{\mathsf{sk}}_{x,0}|\psi^{\mathsf{sk}}_{x,1}\rangle|^2\big]\le 4\varepsilon(\lambda)+\mathsf{negl}(\lambda)$".
--
--   **Formalization Note** The hypothesis $m_1(\lambda)\ge1$ is added: with $m_1=0$ the stage-1 answer is empty, so the second stage of the game asks for nothing. It is asked only for $\lambda\ge1$, since the negligible function can take any nonnegative value at $\lambda=0$. With $\varphi_{x,b}$ the unnormalized non-aborting slice at anchor value $x$, the weight is $\|\varphi_{x,0}\|^2$ divided by the non-abort probability (the norm does not depend on $b$, since the middle party never acts on the anchor), so each term is $|\langle\varphi_{x,0},\varphi_{x,1}\rangle|^2/\|\varphi_{x,0}\|^2$, read as $0$ when $\varphi_{x,0}=0$. The average over the game sample ignores the sample's own $b_0$.
-- source:
--   Bartusek, Huang, Orshansky, Yuen, How To Track Qubits Through Space and Time (Or: Sailing in a Quantum Boat), STOC 2027 submission 60 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/60.pdf), p. 43, Lemma 6.16.

import Definitions.hex_76.hex_1b.Def_QubitTracking_MSAdv

set_option autoImplicit false

namespace QubitTracking

theorem lemma_6_16 (n ne m1 : ℕ → ℕ) (hn : PPADSIS.SubexpSIS.PolyBounded n)
    (hne : PPADSIS.SubexpSIS.PolyBounded ne) (hm1 : PPADSIS.SubexpSIS.PolyBounded m1)
    (hnl : ∀ l, l ≤ n l) (hm1pos : ∀ l, 1 ≤ l → 1 ≤ m1 l)
    (A : (l : ℕ) → MSAdv (ne l) (n l) 1 (m1 l)) (hA : MSEfficient (m0 := fun _ => 1) A .search)
    (hε' : ∃ p : ℕ → ℕ, PPADSIS.SubexpSIS.PolyBounded p ∧
      ∀ l, (1 : ℝ) ≤ (p l : ℝ) * (A l).notAbortProb .search) :
    ∃ ν : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible ν ∧
      ∀ l,
        (avg fun ω : GSample (ne l) (n l) 1 (m1 l) =>
            ∑ x : Bits (Fin (ne l)),
              let φ : ZMod 2 → Bits (A l).W → ℂ := fun b w =>
                (A l).beforeSplit .search
                  (ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2.1, fun _ => b, ω.2.2.2.2.2.2)
                  (Sum.elim x w)
              Complex.normSq (inner' (φ 0) (φ 1)) / normSq (φ 0)) /
          (A l).notAbortProb .search ≤
        4 * (A l).lossGivenNotAbort .search + ν l := by sorry

end QubitTracking
