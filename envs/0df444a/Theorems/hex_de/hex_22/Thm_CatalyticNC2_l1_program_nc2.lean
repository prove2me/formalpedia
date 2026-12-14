-- Prove2me | Theorems.hex_de.hex_22.Thm_CatalyticNC2_l1_program_nc2
-- name    : CatalyticNC2.l1_program_nc2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T08:08:53.700833+00:00
-- url     : https://prove2.me/theorems/de225dd5-487f-5a95-9691-238675a5392d
-- title:
--   A register program evaluating circuits of depth $O(\log^2 n)$ with $O(\log n\log\log n)$ clean bits
-- statement:
--   This is the register-program form of the second headline regime: the algorithm itself, before it is compiled to a Turing machine.
--
--   The register language is the one used by the platform's catalytic matching development: a program has a fixed number of registers holding numbers below $2^w$ for a width $w$, a read-only input head, a head on the catalytic tape and an output, and is built from register arithmetic, head moves, catalytic writes, emits, conditionals and loops. Initially all registers are $0$ except register $0$, which holds the input length plus $2$. Write $\ell(n)=\lfloor\log_2(n+2)\rfloor+1$.
--
--   Let $a$ be a natural number. There are a number of registers $R\ge 1$, a width constant $c\ge 1$, exponents $e$ and $k$, and one program $P$ with the following property. Let $I$ be a valid circuit-evaluation instance with depth bound $D$ and encoding length $n=|\operatorname{enc}(I)|$, suppose $D\le a\lfloor\log_2 n\rfloor^2$, and write $\lambda=\lfloor\log_2\lfloor\log_2 n\rfloor\rfloor$. Then for every catalytic tape $\tau$ with $|\tau|\ge n^{e}$, the program $P$ run on $(\operatorname{enc}(I),\tau)$ with registers of width $c\,\ell(n)\,\lambda$ terminates within
--
--   $$n^{k\lambda}$$
--
--   program steps, leaves the catalytic tape equal to $\tau$, and has output exactly the value of the designated output gate.
--
--   Together with the wide-register compiler and the width program, this implies Theorem 2(2).
--
--   **Formalization Note** The program receives only the instance, so it must choose the slab depth itself. The catalytic tape may be longer than $n^e$; the extra cells must be left as they are.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 2, Theorem 2, item 2, and its proof on p. 9 (reduction step: the algorithm as a register program)

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_66.hex_3f.Def_CMatch_IF

namespace CatalyticNC2

theorem l1_program_nc2 (a : ℕ) :
    ∃ (R c e k : ℕ) (P : CatalyticMatching.Impl.Prog R), 1 ≤ R ∧ 1 ≤ c ∧
      ∀ I : Instance, I.Valid →
        let n : ℕ := I.encode.length
        I.depthBound ≤ a * (Nat.log 2 n) ^ 2 →
        ∀ τ : List Bool, n ^ e ≤ τ.length →
          ∃ (s' : CatalyticMatching.Impl.St R) (t : ℕ),
            CatalyticMatching.Impl.Exec I.encode
              (c * (CatalyticMatching.General.logBudget n * Nat.log 2 (Nat.log 2 n))) P
              (CatalyticMatching.Impl.initSt I.encode τ) s' t ∧
            s'.cat = τ ∧ s'.out = [I.value] ∧
            t ≤ n ^ (k * Nat.log 2 (Nat.log 2 n)) := by sorry

end CatalyticNC2
