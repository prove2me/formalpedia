-- Prove2me | Theorems.hex_f2.hex_69.Thm_PositivityTheory_KB_SpectralGap_GlueK_mem_Kg_zero
-- name    : PositivityTheory.KB.SpectralGap.GlueK.mem_Kg_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:12:05.777569+00:00
-- url     : https://prove2.me/theorems/f269c664-2552-5f64-b714-bf55de9c9aea
-- title:
--   Glue K: mem Kg zero
-- statement:
--   The Glue K construction uses the mem Kg zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/PGlueK.lean#L47-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/PGlueK.lean#L47-L57

import Definitions.hex_6c.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_Arith
import Definitions.hex_62.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PGlueK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.GlueK
variable (L : Type) [Field L] [NumberField L] (N : ℕ)

theorem PositivityTheory.KB.SpectralGap.GlueK.mem_Kg_zero (π : 𝓞 L) (g : Matrix.SpecialLinearGroup (Fin N) L) :
    g ∈ Kg L N π 0 ↔ ∃ a, iO L N a = g := by sorry
