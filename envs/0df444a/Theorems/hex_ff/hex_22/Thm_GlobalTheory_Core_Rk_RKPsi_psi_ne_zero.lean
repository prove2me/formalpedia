-- Prove2me | Theorems.hex_ff.hex_22.Thm_GlobalTheory_Core_Rk_RKPsi_psi_ne_zero
-- name    : GlobalTheory.Core.Rk.RKPsi.psi_ne_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:24:51.63413+00:00
-- url     : https://prove2.me/theorems/ff221ad9-9798-53ce-9aae-5e6b8efa2a82
-- title:
--   RKPsi: psi ne zero
-- statement:
--   The RKPsi construction uses the psi ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/HtPsiLeIffExists.lean#L75-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/HtPsiLeIffExists.lean#L75-L79

import Mathlib
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_a3.hex_66.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HtPsiLeIffExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open NumberField Formalism.BasicNotions
variable (D : D7) (u : D.what₂.Word)

theorem GlobalTheory.Core.Rk.RKPsi.psi_ne_zero (h : RKPsi D u) : Psi D u ≠ 0 := by sorry
