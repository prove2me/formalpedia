-- Prove2me | Theorems.hex_f7.hex_12.Thm_CatalyticNC2_slabTrace_getElem
-- name    : CatalyticNC2.slabTrace_getElem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T08:45:48.485608+00:00
-- url     : https://prove2.me/theorems/f71208c5-bb56-5d3a-a21f-7da46476383f
-- title:
--   Positions in the flattened slab recursion, and its length
-- statement:
--   This describes the flattened sequence of primitive operations of the slab recursion by positions.
--
--   Let $d\ge 2$, let $\ell$ be a slab number, and let $t_\ell$ be the length of the sequence of primitive operations of slab $\ell$. Then
--
--   1. for every position $i<t_\ell$, the operation at position $i$ is the one found by division: for slab $\ell\ge1$ and $\mathrm{blk}=t_{\ell-1}+2$, it is $\mathsf{pre}(\ell,j)$ if $i\bmod\mathrm{blk}=0$, it is $\mathsf{post}(\ell,j)$ if $i\bmod\mathrm{blk}=\mathrm{blk}-1$, where $j$ is entry number $\lfloor i/\mathrm{blk}\rfloor$ of the full schedule, and otherwise it is the operation at position $(i\bmod\mathrm{blk})-1$ of slab $\ell-1$;
--   2. the lengths satisfy
--   $$t_{\ell+1}=(4d-4)\,(t_\ell+2).$$
--
--   So a program can run the whole recursion as one loop over positions, keeping only the position as a counter and decoding it with divisions.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 8, Section 4, paragraph "Resources and uniformity" (the step number in the $(4d-4)$-step schedule)

import Mathlib
import Definitions.hex_f8.hex_6c.Def_CatalyticNC2_Schedule
import Definitions.hex_11.hex_83.Def_CatalyticNC2_SlabRecursion
import Definitions.hex_b5.hex_5d.Def_CatalyticNC2_Trace

namespace CatalyticNC2

theorem slabTrace_getElem (d : ℕ) (hd : 2 ≤ d) (ℓ i : ℕ) (hi : i < (slabTrace d ℓ).length) :
    (slabTrace d ℓ)[i]? = some (nthPrim d ℓ i) ∧
      (slabTrace d (ℓ + 1)).length = (4 * d - 4) * ((slabTrace d ℓ).length + 2) := by sorry

end CatalyticNC2
