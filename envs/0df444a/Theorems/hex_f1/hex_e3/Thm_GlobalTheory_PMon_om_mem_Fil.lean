-- Prove2me | Theorems.hex_f1.hex_e3.Thm_GlobalTheory_PMon_om_mem_Fil
-- name    : GlobalTheory.PMon.om_mem_Fil
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T16:44:26.052707+00:00
-- url     : https://prove2.me/theorems/f1e35f64-30a6-5ad9-ba0e-b5c991e0961c
-- title:
--   PMon: om mem Fil
-- statement:
--   The PMon construction uses the om mem Fil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/FiltrationZeroMembership.lean#L49-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/FiltrationZeroMembership.lean#L49-L53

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
variable (P)

theorem GlobalTheory.PMon.om_mem_Fil (x : Om l) : algebraMap (Om l) P.R.BdR x ∈ Fil P 0 := by sorry
