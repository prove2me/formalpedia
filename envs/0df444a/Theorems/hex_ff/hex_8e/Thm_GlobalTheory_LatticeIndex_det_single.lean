-- Prove2me | Theorems.hex_ff.hex_8e.Thm_GlobalTheory_LatticeIndex_det_single
-- name    : GlobalTheory.LatticeIndex.det_single
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:00:57.769129+00:00
-- url     : https://prove2.me/theorems/ff8e02bb-2749-50bf-81c5-d6daf4ee45d1
-- title:
--   Lattice Index: det single
-- statement:
--   The Lattice Index construction uses the det single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/IndexRangeMatrix.lean#L279-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/IndexRangeMatrix.lean#L279-L283

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_24.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IndexRangeMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.LatticeIndex
variable {E : Type} [Field E] [NumberField E] {n : ℕ}

theorem GlobalTheory.LatticeIndex.det_single : Matrix.det (Matrix.of fun i j : Fin n => (Pi.single j 1 : Fin n → E) i) = 1 := by sorry
