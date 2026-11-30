-- Prove2me | Theorems.hex_e3.hex_0d.Thm_GlobalTheory_RSJ_Model_eLast_vecMul_secRow
-- name    : GlobalTheory.RSJ.Model.eLast_vecMul_secRow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:24:24.639343+00:00
-- url     : https://prove2.me/theorems/e30d4262-d59e-5794-81cd-e6860e5f9963
-- title:
--   Model: e Last vec Mul sec Row
-- statement:
--   The Model construction uses the e Last vec Mul sec Row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NegOneNotMemNatLat.lean#L36-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NegOneNotMemNatLat.lean#L36-L45

import Mathlib
import Definitions.hex_88.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ZintZero
import Definitions.hex_50.hex_14.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NegOneNotMemNatLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.RSJ GlobalTheory.RSJ.Model
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.RSJ.Model.eLast_vecMul_secRow {R : Type*} [CommRing R] {n : ℕ} (y : Fin (n + 1) → R) :
    Matrix.vecMul (eLast R (n + 1)) (secRow y) = y := by sorry
