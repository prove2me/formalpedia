-- Prove2me | Theorems.hex_de.hex_f0.Thm_AutobidInapprox_claim_A_1_explicit
-- name    : AutobidInapprox.claim_A_1_explicit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:45:19.796971+00:00
-- url     : https://prove2.me/theorems/def0c69b-436f-5743-ae0d-083195d3c1b3
-- title:
--   Claim A.1 with explicit constants: $c=d$ for $r^d$, $c=\eta$ for $e^{\eta(r-1)}$
-- statement:
--   This is Claim A.1 with the explicit constants that appear in its proof.
--
--   Fix a multiplier cap $M$ and a safe multiplier $m_{\mathrm{safe},i}$ with $1 \le m_{\mathrm{safe},i} \le M$. An update function $\psi:[0,\infty]\to\mathbb R$ of the cumulative value-to-payment ratio $r$ satisfies the **preconditions of Lemma 4.8 with constant $c$** if
--
--   1. $\psi$ is nondecreasing and takes values in $[1, M]$;
--   2. $\psi(r) = m_{\mathrm{safe},i}$ for every $r < 1$;
--   3. for every $s > 0$,
--   $$
--   \psi(1+s) \;\ge\; \min\{M,\ (1+cs)\, m_{\mathrm{safe},i}\}.
--   $$
--
--   Consider the three update rules of the paper (p. 22):
--
--   - **(11) step rule:** $\psi(r) = m_{\mathrm{safe},i}$ if $r<1$ and $\psi(r) = M$ otherwise;
--   - **(12) polynomial rule of degree $d \in \mathbb N$:** $\psi(r) = m_{\mathrm{safe},i}$ if $r<1$ and $\psi(r)=\min(M, m_{\mathrm{safe},i}\, r^d)$ if $r \ge 1$;
--   - **(13) exponential rule with rate $\eta \ge 0$:** $\psi(r) = m_{\mathrm{safe},i}$ if $r<1$ and $\psi(r)=\min(M, m_{\mathrm{safe},i}\, e^{\eta(r-1)})$ if $r\ge 1$.
--
--   Then:
--
--   1. the step rule (11) satisfies the preconditions of Lemma 4.8 with **every** constant $c \in \mathbb R$;
--   2. the polynomial rule (12) of degree $d$ satisfies them with $c = d$;
--   3. the exponential rule (13) with rate $\eta \ge 0$ satisfies them with $c = \eta$.
--
--   Claim A.1 only asserts that some positive constant works for each rule. This version records the constants $c=d$ and $c=\eta$ used in its proof. Those constants control the convergence rate in Lemma 4.8.
--
--   **Formalization Note** The ratio lives in $[0,\infty]$ (`ℝ≥0∞`); at $r=\infty$ rules (12) and (13) take their limit value $M$. The degree $d$ ranges over all natural numbers (including $d=0$), and the rate $\eta$ over all nonnegative reals.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, update rules (11)-(13) (p. 22) and proof of Claim A.1 (p. 34)

import Mathlib
import Definitions.hex_c3.hex_f0.Def_AutobidInapprox_UpdateRules

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Claim A.1 with the explicit constants of its proof** (arXiv:2602.09110v1, p. 34). For a safe
multiplier `m_{safe,i} ∈ [1, M]`: the step rule (11) satisfies the preconditions of Lemma 4.8 with
every constant `c`; the polynomial rule (12) of degree `d` satisfies them with `c = d`
(Bernoulli's inequality); the exponential rule (13) with rate `η ≥ 0` satisfies them with
`c = η` (`e^x ≥ 1 + x`). -/
theorem claim_A_1_explicit (ms M : ℝ) (h1 : 1 ≤ ms) (h2 : ms ≤ M) :
    (∀ c : ℝ, IsSafeUpdate M ms c (psiStep ms M)) ∧
    (∀ d : ℕ, IsSafeUpdate M ms d (psiPoly ms M d)) ∧
    (∀ η : ℝ, 0 ≤ η → IsSafeUpdate M ms η (psiExp ms M η)) := by sorry

end AutobidInapprox
