-- Prove2me | Theorems.hex_e7.hex_c3.Thm_GlobalTheory_FinGL_Mir_edgeSum_mul
-- name    : GlobalTheory.FinGL.Mir.edgeSum_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:14:34.227963+00:00
-- url     : https://prove2.me/theorems/e7c318ed-50c8-5e36-a094-6d8ba24d1f49
-- title:
--   Mir: edge Sum mul
-- statement:
--   The Mir construction uses the edge Sum mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L270-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L270-L281

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_46.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankMirabolicWhittakerEigenspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.Mir
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {F : Type} [Field F] [Fintype F] {n : ℕ}
omit [Fintype F]

theorem GlobalTheory.FinGL.Mir.edgeSum_mul (Ed : Fin n → Fin n → Prop) [DecidableRel Ed] (hE : ∀ i j, Ed i j → j.val = i.val + 1)
    {x y : GL (Fin n) F} (hx : x ∈ unip F n) (hy : y ∈ unip F n) :
    edgeSum Ed (x * y) = edgeSum Ed x + edgeSum Ed y := by sorry
