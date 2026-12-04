-- Prove2me | Theorems.hex_e3.hex_d8.Thm_DynStrings_Supplement_wordram_cost_measurable
-- name    : DynStrings.Supplement.wordram_cost_measurable
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T20:34:42.141696+00:00
-- url     : https://prove2.me/theorems/e3d895c8-7ab9-56e2-96f9-092c49179496
-- title:
--   Measurability of Word-RAM execution costs
-- statement:
--   For any program family in the Word-RAM model and for a fixed operation sequence, junk memory, and operation index, the resident space, running time, and transient space are measurable random variables under the product coin model.
-- source:
--   Duyster, Kociumaka, and Komlós, Optimal Dynamic Strings in Compressed Space. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1243.pdf#page=29

import Definitions.hex_83.hex_91.Def_DynStrings_Supplement_DynOps
open DynStrings.Supplement MeasureTheory

theorem DynStrings.Supplement.wordram_cost_measurable :
    ∀ (w : ℕ) (D : DataStructure) (junk : ℕ → ℕ → BitVec w) (σ : List Op) (s : ℕ),
      Measurable (fun ω => resident D junk σ ω s) ∧
      Measurable (fun ω => opTime D junk σ ω s) ∧
      Measurable (fun ω => opTransient D junk σ ω s) := by sorry
