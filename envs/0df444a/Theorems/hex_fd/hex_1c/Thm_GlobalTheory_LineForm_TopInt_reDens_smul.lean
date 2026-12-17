-- Prove2me | Theorems.hex_fd.hex_1c.Thm_GlobalTheory_LineForm_TopInt_reDens_smul
-- name    : GlobalTheory.LineForm.TopInt.reDens_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:45:50.80362+00:00
-- url     : https://prove2.me/theorems/fd1c9d15-f542-591e-8867-6f253bcd0d8b
-- title:
--   Top Int: re Dens smul
-- statement:
--   The Top Int construction uses the re Dens smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolAtlasTopFormIntegralFiniteAdditiveHomogeneous.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolAtlasTopFormIntegralFiniteAdditiveHomogeneous.lean#L39-L41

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

theorem GlobalTheory.LineForm.TopInt.reDens_smul (t : ℝ) (α : A.Fld) (i : A.ι) (v : V n) :
    A.reDens ((t : ℂ) • α) i v = t * A.reDens α i v := by sorry
