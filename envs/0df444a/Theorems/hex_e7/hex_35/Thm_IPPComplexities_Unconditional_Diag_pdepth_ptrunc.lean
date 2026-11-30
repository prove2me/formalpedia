-- Prove2me | Theorems.hex_e7.hex_35.Thm_IPPComplexities_Unconditional_Diag_pdepth_ptrunc
-- name    : IPPComplexities.Unconditional.Diag.pdepth_ptrunc
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:53:52.498954+00:00
-- url     : https://prove2.me/theorems/e7359d6d-87e2-50c1-aa6f-7b6bcc7eb279
-- title:
--   Truncated plans have bounded depth
-- statement:
--   For every interaction plan $s$ and every $d\in\mathbb N$, the truncated plan $\mathrm{trunc}_d(s)$ (definition `IPPComplexities_Unconditional_DiagLaw`) has depth at most $d$:
--
--   $$
--   \mathrm{depth}(\mathrm{trunc}_d(s))\le d.
--   $$
--
--   This is the structural half of the truncation step in the proof of Theorem 1.1.
-- source:
--   Amit–Goldreich, On the Complexities of Interactive Proofs of Proximity, STOC 2027 submission #297, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/297.pdf, proof of Theorem 1.1 (pp. 8–9)

import Definitions.hex_3a.hex_13.Def_IPPComplexities_Unconditional_DiagLaw

namespace IPPComplexities.Unconditional.Diag

theorem pdepth_ptrunc {n : ℕ} (d : ℕ) (s : Plan n) : pdepth (ptrunc d s) ≤ d := by sorry

end IPPComplexities.Unconditional.Diag
