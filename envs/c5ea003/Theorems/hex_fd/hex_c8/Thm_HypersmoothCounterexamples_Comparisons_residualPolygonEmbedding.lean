-- Prove2me | Theorems.hex_fd.hex_c8.Thm_HypersmoothCounterexamples_Comparisons_residualPolygonEmbedding
-- name    : HypersmoothCounterexamples.Comparisons.residualPolygonEmbedding
-- status  : Proved
-- author  : @username
-- created : 2026-11-27T15:04:04.421459+00:00
-- url     : https://prove2.me/theorems/fdc88bed-9bcc-5273-abaf-e9a67afb0035
-- title:
--   Lemma 9.1 — Cantor shift embedding into the stronger binary residual part
-- statement:
--   The set $Y_s^*$ consists of arrays for which every nonzero integral displacement has cofinal disagreements on an affine translate of every rational hyperplane meeting the strictly positive orthant.
--
--   For $r\ge1$, the free part of $C_r$ admits a continuous injective
--   reduction into $B_{r+2}\restriction Y_{r+2}^*$. In particular
--   $C_r\le_B B_{r+2}\restriction Y_{r+2}^*$.
-- source:
--   Two commuting maps and the failure of hypersmoothness for binary quadrant shifts, comparison manuscript, Lemma 9.1 (low:polygon), TeX line 1194

import Definitions.hex_4c.hex_b3.Def_QuadrantResidual20261127
set_option autoImplicit false
open HypersmoothCounterexamples
open HypersmoothCounterexamples.Comparisons
open Filter

theorem HypersmoothCounterexamples.Comparisons.residualPolygonEmbedding
    (r : ℕ) (hr : 1 ≤ r) :
    (∃ f : FreeArray r Cantor → StrongResidualArray (r + 2),
      Continuous f ∧ Function.Injective f ∧
        ∀ x y, FreeShiftRel r Cantor x y ↔ StrongResidualRel (r + 2) (f x) (f y)) ∧
    BorelReducible (ShiftRel r Cantor) (StrongResidualRel (r + 2)) := by sorry
