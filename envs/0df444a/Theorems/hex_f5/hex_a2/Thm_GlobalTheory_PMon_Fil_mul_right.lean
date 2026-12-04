-- Prove2me | Theorems.hex_f5.hex_a2.Thm_GlobalTheory_PMon_Fil_mul_right
-- name    : GlobalTheory.PMon.Fil_mul_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T16:44:05.651011+00:00
-- url     : https://prove2.me/theorems/f5a241f6-766d-5e9f-913c-d33c45fdc9f9
-- title:
--   PMon: Fil mul right
-- statement:
--   The PMon construction uses the Fil mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/FiltrationZeroMembership.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/FiltrationZeroMembership.lean#L30-L31

import Mathlib
import Definitions.hex_25.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmSt
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst TensorProduct
open GlobalTheory GlobalTheory.PMon
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
variable {P}

theorem GlobalTheory.PMon.Fil_mul_right {a : ℤ} {x y : P.R.BdR} (hx : x ∈ Fil P a) (hy : y ∈ Fil P 0) : x * y ∈ Fil P a := by sorry
