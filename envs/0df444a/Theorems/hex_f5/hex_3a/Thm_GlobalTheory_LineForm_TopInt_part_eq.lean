-- Prove2me | Theorems.hex_f5.hex_3a.Thm_GlobalTheory_LineForm_TopInt_part_eq
-- name    : GlobalTheory.LineForm.TopInt.part_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:32:37.008628+00:00
-- url     : https://prove2.me/theorems/f53ae117-8ab2-5165-b331-a1b434328567
-- title:
--   Top Int: part eq
-- statement:
--   The Top Int construction uses the part eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolAtlasTopFormIntegralFiniteAdditiveHomogeneous.lean#L52-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolAtlasTopFormIntegralFiniteAdditiveHomogeneous.lean#L52-L58

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_8e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSubOfIsForm
import Definitions.hex_b9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueMeasUnivNeTopOfCompactStatement
import Definitions.hex_77.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasTopFormIntegralFiniteAdditiveHomogeneous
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
open Set MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ENNReal
open GlobalTheory.CxForm GlobalTheory.ChartGlue
open GlobalTheory GlobalTheory.LineForm GlobalTheory.LineForm.TopInt
variable {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n)
variable [MeasurableSpace M]

theorem GlobalTheory.LineForm.TopInt.part_eq (γ : A.Fld) (ε : ℤˣ) (r : A.ι → V n → ℝ) (h : ∀ i v, ((ε : ℤ) : ℝ) * A.reDens γ i v = r i v) :
    A.part γ ε = G A r := by sorry
