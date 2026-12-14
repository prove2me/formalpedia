-- Prove2me | Theorems.hex_f6.hex_fe.Thm_CatalyticNC2_l1_width_nc2
-- name    : CatalyticNC2.l1_width_nc2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T08:08:40.597959+00:00
-- url     : https://prove2.me/theorems/f6fec5be-a58d-5555-9179-71277e0391f2
-- title:
--   A logspace register program computing the width $\ell(n)\log\log n$
-- statement:
--   This is the small program that computes the register width needed for Theorem 2(2).
--
--   The register language is the one used by the platform's catalytic matching development: a program has a fixed number of registers holding numbers below $2^w$ for a width $w$, a read-only input head, a head on the catalytic tape and an output, and is built from register arithmetic, head moves, catalytic writes, emits, conditionals and loops. Initially all registers are $0$ except register $0$, which holds the input length plus $2$. Write $\ell(n)=\lfloor\log_2(n+2)\rfloor+1$.
--
--   There are a number of registers $R\ge1$, a width constant $c\ge1$, an exponent $k$, a program $W$ and one of its registers $\rho$ with the following property. Let $I$ be a valid circuit-evaluation instance and $n=|\operatorname{enc}(I)|$. Then for every catalytic tape $\tau$, the program $W$ run on $(\operatorname{enc}(I),\tau)$ with registers of width $c\,\ell(n)$ terminates within $n^k$ program steps, leaves the catalytic tape equal to $\tau$, writes no output, and ends with
--
--   $$\text{register }\rho\;=\;\ell(n)\cdot\lfloor\log_2\lfloor\log_2 n\rfloor\rfloor .$$
--
--   **Formalization Note** This statement is not in the source; it is a bookkeeping step of the formalization, used with the wide-register compiler.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 2, Theorem 2, item 2 (bookkeeping step of the formalization: the quantity $\log n\log\log n$)

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_66.hex_3f.Def_CMatch_IF

namespace CatalyticNC2

theorem l1_width_nc2 :
    ∃ (R c k : ℕ) (Wd : CatalyticMatching.Impl.Prog R) (ρ : Fin R), 1 ≤ R ∧ 1 ≤ c ∧
      ∀ I : Instance, I.Valid →
        let n : ℕ := I.encode.length
        ∀ τ : List Bool,
          ∃ (sw : CatalyticMatching.Impl.St R) (tw : ℕ),
            CatalyticMatching.Impl.Exec I.encode
              (c * CatalyticMatching.General.logBudget n) Wd
              (CatalyticMatching.Impl.initSt I.encode τ) sw tw ∧
            sw.cat = τ ∧ sw.out = [] ∧
            sw.reg ρ = CatalyticMatching.General.logBudget n * Nat.log 2 (Nat.log 2 n) ∧
            tw ≤ n ^ k := by sorry

end CatalyticNC2
