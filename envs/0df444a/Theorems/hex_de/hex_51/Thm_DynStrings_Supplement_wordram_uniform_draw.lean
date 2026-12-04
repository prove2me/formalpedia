-- Prove2me | Theorems.hex_de.hex_51.Thm_DynStrings_Supplement_wordram_uniform_draw
-- name    : DynStrings.Supplement.wordram_uniform_draw
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T20:34:42.524094+00:00
-- url     : https://prove2.me/theorems/de518b3e-1436-5a80-8a5b-6fa3d0621e8f
-- title:
--   Uniformity of a fixed Word-RAM draw
-- statement:
--   At a fixed coin index, the Word-RAM instruction that draws below a positive bound $r$ has a measurable output and gives each integer $j<r$ probability $1/r$.
-- source:
--   Duyster, Kociumaka, and Komlós, Optimal Dynamic Strings in Compressed Space. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1243.pdf#page=28

import Definitions.hex_33.hex_f3.Def_DynStrings_Supplement_WordRAM
open DynStrings.Supplement MeasureTheory

theorem DynStrings.Supplement.wordram_uniform_draw :
    ∀ (k r j : ℕ), j < r →
      Measurable (fun ω : Coins => draw (ω k) r) ∧
      coinLaw {ω : Coins | draw (ω k) r = j} = 1 / (r : ENNReal) := by sorry
