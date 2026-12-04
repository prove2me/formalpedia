-- Prove2me | Theorems.hex_ea.hex_7a.Thm_GlobalTheory_PsCo_Pc3_RangeSh_shape_right
-- name    : GlobalTheory.PsCo.Pc3.RangeSh.shape_right
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T07:20:30.672947+00:00
-- url     : https://prove2.me/theorems/ea7a42a5-be2b-5a16-a9fe-87c426ce5950
-- title:
--   Range Sh: shape right
-- statement:
--   The Range Sh construction uses the shape right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShapeIntegratedOperatorRangesPolynomial.lean#L119-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShapeIntegratedOperatorRangesPolynomial.lean#L119-L137

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_f4.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsLastRest
import Definitions.hex_76.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolyEntriesConjLeftRightMul
import Definitions.hex_b0.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffDiagBlockNormContInv
import Definitions.hex_0f.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactPseudoUnitaryOffDiagNormSublevelStatement
import Definitions.hex_4e.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitarySignsHaarIsMulRightInvariant
import Definitions.hex_25.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShapeIntegratedOperatorRangesPolynomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial GlobalTheory.OpTrace
open Formalism.REAL (UJ KG toM toMK muK)
open GlobalTheory.PsCo.Pc1
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc3 GlobalTheory.PsCo.Pc3.RangeSh
variable {n : ℕ}

theorem GlobalTheory.PsCo.Pc3.RangeSh.shape_right {ε : Fin n → Bool} {d : ℕ} {φ : Mat n → ℂ} (hφ : φ ∈ ShapeM ε d) (g : UJ ε) :
    (fun k : KG ε => φ (toM (g * (k : UJ ε)))) ∈ polyK ε d := by sorry
