-- Prove2me | Theorems.hex_f3.hex_25.Thm_Barbosa2026PropO_lemma_8
-- name    : Barbosa2026PropO.lemma_8
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:01:38.741783+00:00
-- url     : https://prove2.me/theorems/f325a30d-6f0f-58dd-99a8-0a839db5014b
-- title:
--   Lemma 8: in a critical digraph every vertex is a first and a last vertex
-- statement:
--   In a critical k-digraph (k ≥ 1) every vertex is the first vertex of some diedge and the last vertex of some diedge.
-- source:
--   R. P. Barbosa, The minimum number of edges in 3-digraphs with Property O, arXiv:2612.16926 (2026), Lemma 8

import Definitions.hex_af.hex_05.Def_Barbosa2026PropO_Defs
import Mathlib

namespace Barbosa2026PropO

open Finset

theorem lemma_8 {α : Type*} [DecidableEq α] {k : ℕ} (hk : 0 < k) (V : Finset α)
    (E : Finset (Fin k → α)) (hc : IsCritical k V E) :
    ∀ v ∈ V, (∃ e ∈ E, first hk e = v) ∧ (∃ e ∈ E, last hk e = v) := by
  sorry

end Barbosa2026PropO
