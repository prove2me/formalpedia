-- Prove2me | Theorems.hex_df.hex_a0.Thm_CatalyticNC2_nc2_in_almost_catalytic_logspace
-- name    : CatalyticNC2.nc2_in_almost_catalytic_logspace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T06:42:24.930598+00:00
-- url     : https://prove2.me/theorems/dfa06b03-32f5-5cd2-a9fb-5852e040cc88
-- title:
--   Theorem 2(2): $\mathsf{NC}^2$ circuits with $O(\log n\log\log n)$ clean space and polynomial catalytic space
-- statement:
--   This is the second headline regime: circuits of depth $O(\log^2 n)$ with slightly more than logarithmic clean space.
--
--   Let $a$ be a natural number. There are one deterministic catalytic machine $M$ and one constant $c$, depending only on $a$, with the following property. Let $I$ be a valid circuit-evaluation instance with depth bound $D$, let $n=|\operatorname{enc}(I)|$ be the length of its encoding, and suppose
--
--   $$D\le a\,\lfloor\log_2 n\rfloor^{2}.$$
--
--   Write $\lambda=\lfloor\log_2\lfloor\log_2 n\rfloor\rfloor$. Then for every initial catalytic tape $\tau$ of length $n^{c}$, the machine $M$ on input $\operatorname{enc}(I)$ halts within $n^{c\lambda}$ steps, outputs exactly the value of the designated output gate, keeps its work head on the first $c\,\lfloor\log_2 n\rfloor\,\lambda$ cells of the work tape, and halts with the catalytic tape equal to $\tau$.
--
--   Since the depth bound covers every polynomial-size circuit of depth $O(\log^2 n)$, this evaluates $\mathsf{NC}^2$ circuits in catalytic space with $O(\log n\log\log n)$ clean bits, in time $n^{O(\log\log n)}$.
--
--   **Formalization Note** A valid instance has $n\ge 8$, so $\lambda\ge 1$. The depth bound $D$ is part of the input, and $D=0$ is allowed.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 1 to 2, Theorem 2, item 2 (restated on p. 9)

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_95.hex_d5.Def_CatalyticNC2_Evaluates

namespace CatalyticNC2

theorem nc2_in_almost_catalytic_logspace (a : ℕ) :
    ∃ (M : CatalyticMatching.General.Machine) (c : ℕ),
      ∀ I : Instance, I.Valid →
        let n : ℕ := I.encode.length
        I.depthBound ≤ a * (Nat.log 2 n) ^ 2 →
        ∀ τ : List Bool, τ.length = n ^ c →
          Evaluates M I.encode τ [I.value]
            (c * Nat.log 2 n * Nat.log 2 (Nat.log 2 n))
            (n ^ (c * Nat.log 2 (Nat.log 2 n))) := by sorry

end CatalyticNC2
