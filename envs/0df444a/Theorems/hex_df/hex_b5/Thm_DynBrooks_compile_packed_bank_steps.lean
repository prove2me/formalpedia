-- Prove2me | Theorems.hex_df.hex_b5.Thm_DynBrooks_compile_packed_bank_steps
-- name    : DynBrooks.compile_packed_bank_steps
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T14:26:41.345544+00:00
-- url     : https://prove2.me/theorems/dfb5ae22-e2fb-5e9c-bcd9-fb7e35e31b45
-- title:
--   A finite packed-heap compiler for individual sparse-bank instructions
-- statement:
--   Fix any finite sparse-bank RAM program whose core avoids indirect addressing. Assume the linked full-word comparison and physical directory-fetch blocks. Construct one finite ordinary word-RAM program and constants $C,E,w_0$, independently of the input and word width, together with a state encoding for each $w\ge w_0$. Away from a blocked read, a single bank instruction must produce the correct successor state with no premature completion, or stall permanently if the required capacity fails. Writing $z$ for the larger of the two consecutive sparse populations, the per-instruction costs when the states fit are $$O((1+\lceil\log_2(z+2)\rceil)^2)\text{ time},\qquad O(1+z)\text{ physical cells}.$$ This includes the source operations for fetching, storing, counting and deleting the least occupied key. The intended representation uses direct odd-address directory slots, even compact payload pages, per-bank binary min-heaps, and page back-pointers; the actual machine code and its local correctness are part of the assertion.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Original assembly refinement for the finite one-memory word RAM in the periodic rebuilding construction; local representation, direct dispatch and deletion are required.

import Definitions.hex_ac.hex_8a.Def_DynBrooks_BankStepEncoding
import Definitions.hex_48.hex_ff.Def_DynBrooks_BankDirectory
import Definitions.hex_01.hex_f1.Def_DynApproxIdx_Main_UnsignedCompare

namespace DynBrooks

theorem compile_packed_bank_steps (hcmp : DynApproxIdx.Main.UnsignedCompareSpec)
    (hfetch : SparseFetchSpec) (L : BankProgram) (hdirect : L.direct) :
    ∃ (P : Program) (C : ℝ) (E w₀ : ℕ), 0 ≤ C ∧
      ∀ w : ℕ, w₀ ≤ w → Nonempty (BankStepEncoding L P E C w) := by sorry

end DynBrooks
