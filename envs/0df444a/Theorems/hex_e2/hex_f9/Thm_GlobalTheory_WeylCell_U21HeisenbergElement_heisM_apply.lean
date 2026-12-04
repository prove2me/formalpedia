-- Prove2me | Theorems.hex_e2.hex_f9.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_heisM_apply
-- name    : GlobalTheory.WeylCell.U21HeisenbergElement.heisM_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:50:03.288933+00:00
-- url     : https://prove2.me/theorems/e2f9ccd9-581c-545f-bca9-d8efda9c07e8
-- title:
--   U21 Heisenberg Element: heis M apply
-- statement:
--   The U21 Heisenberg Element construction uses the heis M apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryThreeRankOneSphericalVectorCellValue.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryThreeRankOneSphericalVectorCellValue.lean#L19-L22

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_c8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemShellUIffDepth
import Definitions.hex_19.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapLtSwapIffOfAddTwo
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Definitions.hex_b9.hex_85.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_FIwasawa
import Definitions.hex_88.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryThreeRankOneSphericalVectorCellValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell
open GlobalTheory GlobalTheory.WeylCell GlobalTheory.WeylCell.U21HeisenbergElement
variable {L : Type} [Field L]

theorem GlobalTheory.WeylCell.U21HeisenbergElement.heisM_apply {n : ℕ} (i j k : Fin n) (p q r : L) (s t : Fin n) :
    heisM i j k p q r s t = (if s = t then 1 else 0) + (if i = s ∧ j = t then p else 0) +
      (if j = s ∧ k = t then q else 0) + (if i = s ∧ k = t then r else 0) := by sorry
