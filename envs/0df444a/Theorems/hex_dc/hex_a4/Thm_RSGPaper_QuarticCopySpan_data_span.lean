-- Prove2me | Theorems.hex_dc.hex_a4.Thm_RSGPaper_QuarticCopySpan_data_span
-- name    : RSGPaper.QuarticCopySpan.data_span
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T11:07:30.108603+00:00
-- url     : https://prove2.me/theorems/dca41860-0ab1-5518-a20b-f68edd2f6afe
-- title:
--   Full data span of quartic third derivatives
-- statement:
--   For a channel potential obeying the prescribed grouped quartic coefficients, the mixed third differences of its data gradient span the entire binary data space. The proof accounts for every selector, core, and auxiliary copy.
-- source:
--   S. Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2, Theorem 5.2 and Appendix B. https://hexagonmath.org/2611.01261v2

import Definitions.hex_f3.hex_7d.Def_rsg_quartic_interface

set_option autoImplicit false

theorem RSGPaper.QuarticCopySpan.data_span :
∀ {side : ℕ} (p : RSGPaper.QuarticSliceRead.Potential side),
  RSGPaper.QuarticDataTensor.HomogeneousBound p →
    ∀ (weight : RSGPaper.QuarticChannelLayout.Slot side → RSGPaper.BooleanMonomials.Bit),
      RSGPaper.QuarticSliceRead.QuarticEntries p weight → 0 < side → RSGPaper.QuarticDataSpan.derivatives p = ⊤ := by sorry
