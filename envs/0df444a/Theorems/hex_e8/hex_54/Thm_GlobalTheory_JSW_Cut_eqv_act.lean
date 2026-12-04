-- Prove2me | Theorems.hex_e8.hex_54.Thm_GlobalTheory_JSW_Cut_eqv_act
-- name    : GlobalTheory.JSW.Cut.eqv_act
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:06:05.383424+00:00
-- url     : https://prove2.me/theorems/e854f067-0913-5778-a596-5fa2d0ed5e4c
-- title:
--   Cut: eqv act
-- statement:
--   The Cut construction uses the eqv act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqvCorMulCol.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqvCorMulCol.lean#L20-L27

import Mathlib
import Definitions.hex_41.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportComp
import Definitions.hex_1c.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteCharacterSumEqLocallyConstantOnCompaStatement
import Definitions.hex_57.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactCharAnnihilatorOfMemNhdsZero
import Definitions.hex_d5.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClopenRowVectorOrbitCompactOpenGLStatement
import Definitions.hex_08.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqvCorMulCol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology GlobalTheory.SmGL GlobalTheory.Whittaker
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.Cut
open GlobalTheory.JSW.KirFin

theorem GlobalTheory.JSW.Cut.eqv_act {F : Type} [NormedField F] {ψ : AddChar F ℂ} {n : ℕ} {W : GL (Fin n) F → ℂ}
    (hW : Eqv ψ W) (T : GL (Fin n) F →₀ ℂ) : Eqv ψ (act T W) := by sorry
