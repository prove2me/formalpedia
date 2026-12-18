-- Prove2me | Theorems.hex_e0.hex_4b.Thm_NoLowDegTest_lemma_3_4
-- name    : NoLowDegTest.lemma_3_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:46:20.855485+00:00
-- url     : https://prove2.me/theorems/e04be2d9-4a7e-5576-b08f-5aabb93636c0
-- title:
--   Lemma 3.4 — $\mathbb E_{s\sim\mathcal S}[\nu(\mathcal E_s)]\le\sqrt{1-p^t_{\mathrm{decode}}(C^\perp)^2}$
-- statement:
--   Let $q$ be prime, $C\subseteq\mathbb F_q^n$ a linear code with generator matrix $G$, $t\in\mathbb N$, and $\mathcal S$, $\mathcal E_s$ as in Lemma 3.3. Then $\mathbb E_{s\sim\mathcal S}[\nu(\mathcal E_s)]\le\sqrt{1-p^t_{\mathrm{decode}}(C^\perp)^2}$.
--
--   Differences from the source:
--   - encoding: [n] and F_q^n → a finite index type ι and F_q^ι (n = |ι|; the empty index type is admitted, where the statement holds trivially); reason: same objects with n = |ι|
--   - generalization: generator matrix G ∈ F_q^{k×n} of C (rows a basis) → any G : Matrix (Fin k) ι (ZMod q) whose rows span C; reason: the proof uses only ker G = C^⊥ (Lemma 2.9); a basis matrix is a special case
--   - encoding: E_{s∼S}[ν(E_s)] → Σ_s (if 0 < S(s) then S(s) · ν(E_s) else 0); reason: E_s is undefined when S(s) = 0, and those s have weight 0 in the expectation
--   - encoding: p^t_decode(V) = Σ_s max_{x : Px = s} Pr[e_t = x] for a parity-check matrix P of V (Definition 3.1) → Σ_x (max_{v ∈ V} Pr[e_t = x + v]) / |V|; reason: the syndrome classes of P are the cosets of V = ker P, each summed |V| times; the value does not depend on P
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Lemma 3.4, p. 12

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic

set_option autoImplicit false

open Matrix ComplexOrder

namespace NoLowDegTest

/-- Lemma 3.4, arXiv:2608.00265v1, p. 12: for a linear code `C` (generator matrix `G`, `S` and `E_s`
as in Lemma 3.3), `E_{s∼S}[ν(E_s)] ≤ √(1 − p^t_decode(C^⊥)²)`. -/
theorem lemma_3_4 {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [Fact q.Prime]
    (C : Submodule (ZMod q) (ι → ZMod q)) (k : ℕ) (G : Matrix (Fin k) ι (ZMod q))
    (hG : IsGenMatrix G C) (t : ℕ) :
    (∑ s : Fin k → ZMod q,
        if 0 < synProb G t s then synProb G t s * nu (condLaw G t s) else 0) ≤
      Real.sqrt (1 - pDecode t (dualCode C) ^ 2) := by sorry

end NoLowDegTest
