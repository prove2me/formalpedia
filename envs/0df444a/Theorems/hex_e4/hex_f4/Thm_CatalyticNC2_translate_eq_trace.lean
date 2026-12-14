-- Prove2me | Theorems.hex_e4.hex_f4.Thm_CatalyticNC2_translate_eq_trace
-- name    : CatalyticNC2.translate_eq_trace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T08:46:14.250788+00:00
-- url     : https://prove2.me/theorems/e4f44c84-20ae-5f90-a79a-0ddf1e4fc147
-- title:
--   The recursive slab translator equals its flattened sequence of operations
-- statement:
--   This shows that the recursive slab translators can be run as a flat sequence of primitive operations.
--
--   Let $U$ be an $\mathbb{F}_2$-vector space, $d\ge2$, and let the slab operators $A_{\ell,j}$ and true values $T_{\ell,j}$ satisfy the base, affine and pivot hypotheses of the slab recursion theorem. Then for every slab $\ell$ and every memory $m$, the result of the translator of slab $\ell$ on $m$ equals the result of performing, in order, the primitive operations of the sequence of slab $\ell$:
--
--   $$\operatorname{translate}_\ell(m)=\bigl(p_{t}\circ\cdots\circ p_2\circ p_1\bigr)(m),\qquad (p_1,\dots,p_t)=\text{the sequence of slab }\ell .$$
--
--   The only difference between the two sides is when the bank below is read for the second addition of a step; they agree because the source call in between restores every bank.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 9, proof of Theorem 1, paragraph "Recursive slab oracles and accounting"

import Mathlib
import Definitions.hex_f8.hex_6c.Def_CatalyticNC2_Schedule
import Definitions.hex_11.hex_83.Def_CatalyticNC2_SlabRecursion
import Definitions.hex_b5.hex_5d.Def_CatalyticNC2_Trace

namespace CatalyticNC2

theorem translate_eq_trace {U : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    (d : ℕ) (hd : 2 ≤ d) (A : ℕ → ℕ → U → U → U) (T : ℕ → ℕ → U → U) (h0 : U)
    (hbase : ∀ ℓ, 1 ≤ ℓ → ∀ (Y v : U), A ℓ 1 Y v = T ℓ 1 v)
    (haff : ∀ ℓ, 1 ≤ ℓ → ∀ (j : ℕ) (Y r v : U),
      A ℓ j Y v = A ℓ j Y 0 + A ℓ j Y r + A ℓ j Y (r + v))
    (hpivot : ∀ ℓ, 1 ≤ ℓ → ∀ j, 2 ≤ j → ∀ (Y v : U),
      A ℓ j Y v + A ℓ j (Y + T ℓ (j - 1) v) v = T ℓ j v)
    (ℓ : ℕ) (m : SlabMem U) :
    translate d A h0 ℓ m = (slabTrace d ℓ).foldl (fun m p => applyPrim d A h0 p m) m := by sorry

end CatalyticNC2
