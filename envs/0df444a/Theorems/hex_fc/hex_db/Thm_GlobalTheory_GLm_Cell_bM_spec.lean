-- Prove2me | Theorems.hex_fc.hex_db.Thm_GlobalTheory_GLm_Cell_bM_spec
-- name    : GlobalTheory.GLm.Cell.bM_spec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T22:17:55.205749+00:00
-- url     : https://prove2.me/theorems/fcdb9fc0-5a04-4c26-a7de-84eb41e486c2
-- title:
--   Cell: b M spec
-- statement:
--   The Cell construction uses the b M spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MackeyCellTermOfBlockSizes.lean#L150-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MackeyCellTermOfBlockSizes.lean#L150-L191

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Definitions.hex_2f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MackeyCellTermOfBlockSizes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.Cell
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLm.Cell.bM_spec {p q r s : ℕ} {z : Mt g (p + q)} {z' : Mt g (r + s)} {t : Mt g (p + r)} {t' : Mt g (q + s)}
    (E : Fin p → Fin s → ZMod g) {y₁ : Mt g p} {y₂ : Mt g r} {y₃ : Mt g q} {y₄ : Mt g s}
    (hz : Ov p q z y₁ y₃) (hz' : Ov r s z' y₂ y₄) (ht : Ov p r t y₁ y₂) (ht' : Ov q s t' y₃ y₄) :
    Ov (p + q) (r + s) (bM p q r s z z' t t' E) z z' ∧
    Ov (p + r) (q + s) (cj (p + r) (p + q) p (bM p q r s z z' t t' E)) t t' ∧
    cor p q r s (bM p q r s z z' t t' E) = E := by sorry
