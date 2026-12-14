-- Prove2me | Theorems.hex_dc.hex_73.Thm_CatalyticNC2_l1_width_tradeoff
-- name    : CatalyticNC2.l1_width_tradeoff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T08:08:10.112346+00:00
-- url     : https://prove2.me/theorems/dc736632-6099-5495-be55-b21cdd2d1043
-- title:
--   A logspace register program computing the width $\ell(n)+b+L\log(b+2)$
-- statement:
--   This is the small program that computes the register width needed for the main tradeoff theorem.
--
--   The register language is the one used by the platform's catalytic matching development: a program has a fixed number of registers holding numbers below $2^w$ for a width $w$, a read-only input head, a head on the catalytic tape and an output, and is built from register arithmetic, head moves, catalytic writes, emits, conditionals and loops. Initially all registers are $0$ except register $0$, which holds the input length plus $2$. Write $\ell(n)=\lfloor\log_2(n+2)\rfloor+1$.
--
--   There are a number of registers $R\ge1$, a width constant $c\ge1$, an exponent $k$, a program $W$ and one of its registers $\rho$ with the following property. Let $I$ be a valid circuit-evaluation instance with depth bound $D$, let $1\le b\le D$, and put $x=1^b0\cdot\operatorname{enc}(I)$, $n=|x|$ and $L=\lceil D/b\rceil$. Then for every catalytic tape $\tau$, the program $W$ run on $(x,\tau)$ with registers of width $c\,\ell(n)$ terminates within $n^k$ program steps, leaves the catalytic tape equal to $\tau$, writes no output, and ends with
--
--   $$\text{register }\rho\;=\;\ell(n)+b+L\,\lfloor\log_2(b+2)\rfloor .$$
--
--   Both $b$ and $D$ are written in unary at the start of the input, so the program only has to count, divide and multiply small numbers.
--
--   **Formalization Note** This statement is not in the source; it is a bookkeeping step of the formalization, used with the wide-register compiler.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 1, Theorem 1 (bookkeeping step of the formalization: the quantity $\log n+b+L\log(b+2)$)

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_66.hex_3f.Def_CMatch_IF

namespace CatalyticNC2

theorem l1_width_tradeoff :
    ∃ (R c k : ℕ) (Wd : CatalyticMatching.Impl.Prog R) (ρ : Fin R), 1 ≤ R ∧ 1 ≤ c ∧
      ∀ (b : ℕ) (I : Instance), I.Valid → 1 ≤ b → b ≤ I.depthBound →
        let x : List Bool := unary b ++ I.encode
        let n : ℕ := x.length
        let L : ℕ := (I.depthBound + (b - 1)) / b
        ∀ τ : List Bool,
          ∃ (sw : CatalyticMatching.Impl.St R) (tw : ℕ),
            CatalyticMatching.Impl.Exec x (c * CatalyticMatching.General.logBudget n) Wd
              (CatalyticMatching.Impl.initSt x τ) sw tw ∧
            sw.cat = τ ∧ sw.out = [] ∧
            sw.reg ρ = CatalyticMatching.General.logBudget n + b + L * Nat.log 2 (b + 2) ∧
            tw ≤ n ^ k := by sorry

end CatalyticNC2
