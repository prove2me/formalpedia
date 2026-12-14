-- Prove2me | Theorems.hex_fd.hex_f7.Thm_CatalyticNC2_wide_compile
-- name    : CatalyticNC2.wide_compile
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T08:07:47.357628+00:00
-- url     : https://prove2.me/theorems/fdf7fb22-c6e7-5b69-8708-bf5dca813308
-- title:
--   Compiling register programs with input-dependent register width to catalytic Turing machines
-- statement:
--   This is a compiler statement for register programs whose registers are wider than logarithmic, with the width computed from the input by a first, logspace program.
--
--   The register language is the one used by the platform's catalytic matching development: a program has a fixed number of registers holding numbers below $2^w$ for a width $w$, a read-only input head, a head on the catalytic tape and an output, and is built from register arithmetic, head moves, catalytic writes, emits, conditionals and loops. Initially all registers are $0$ except register $0$, which holds the input length plus $2$. Write $\ell(n)=\lfloor\log_2(n+2)\rfloor+1$.
--
--   Let $W$ be a program with $R_1\ge1$ registers and width constant $c_1\ge 1$, let $\rho$ be one of its registers, and let $P$ be a program with $R_2\ge 1$ registers and width constant $c_2\ge 1$. Then there are a deterministic catalytic Turing machine $M$ and constants $A,B$ such that the following holds for every input $x$ and every catalytic tape $\tau$. Suppose that
--
--   1. $W$, run on $(x,\tau)$ with registers of width $c_1\,\ell(|x|)$, terminates after $t_W$ program steps with the catalytic tape equal to $\tau$ and with empty output, and its register $\rho$ then holds a number $\omega\ge\ell(|x|)$;
--   2. $P$, run on $(x,\tau)$ with registers of width $c_2\,\omega$, terminates after $t$ program steps with catalytic tape $\tau'$ and output $y$.
--
--   Then $M$ on $(x,\tau)$ halts within
--
--   $$A\,(\omega+1)^2\,\bigl(t+t_W+|x|+2\bigr)$$
--
--   steps with catalytic tape $\tau'$ and output $y$, and its work head stays on the first $B\,\omega$ cells of the work tape.
--
--   The platform's existing compiler handles width $c\,\ell(|x|)$ only, which suffices for catalytic logspace. This statement is what Theorem 1 and Theorem 2(2) of the source need in addition, because their clean space exceeds $O(\log n)$.
--
--   **Formalization Note** This statement is not in the source, which works at the level of algorithms; it is the machine-model step of the formalization. The program $P$ is started from the standard initial state, so it does not see the registers of $W$; only the width is passed on.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 1, Theorem 1 (machine-model step of the formalization: clean space $S$ beyond $O(\log n)$)

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF

namespace CatalyticNC2

theorem wide_compile (R₁ c₁ R₂ c₂ : ℕ) (hR₁ : 1 ≤ R₁) (hc₁ : 1 ≤ c₁) (hR₂ : 1 ≤ R₂)
    (hc₂ : 1 ≤ c₂) (Wd : CatalyticMatching.Impl.Prog R₁) (ρ : Fin R₁)
    (P : CatalyticMatching.Impl.Prog R₂) :
    ∃ (M : CatalyticMatching.General.Machine) (A B : ℕ),
      ∀ (x τ : List Bool) (sw : CatalyticMatching.Impl.St R₁) (tw : ℕ)
        (s' : CatalyticMatching.Impl.St R₂) (t : ℕ),
        CatalyticMatching.Impl.Exec x (c₁ * CatalyticMatching.General.logBudget x.length) Wd
          (CatalyticMatching.Impl.initSt x τ) sw tw →
        sw.cat = τ → sw.out = [] →
        CatalyticMatching.General.logBudget x.length ≤ sw.reg ρ →
        CatalyticMatching.Impl.Exec x (c₂ * sw.reg ρ) P
          (CatalyticMatching.Impl.initSt x τ) s' t →
        ∃ t', t' ≤ A * (sw.reg ρ + 1) ^ 2 * (t + tw + x.length + 2) ∧
          (∃ cfg, M.run x τ t' = some cfg ∧ cfg.state = none ∧
            cfg.catalyst = s'.cat ∧ cfg.output = s'.out) ∧
          M.workBound x τ t' (B * sw.reg ρ) := by sorry

end CatalyticNC2
