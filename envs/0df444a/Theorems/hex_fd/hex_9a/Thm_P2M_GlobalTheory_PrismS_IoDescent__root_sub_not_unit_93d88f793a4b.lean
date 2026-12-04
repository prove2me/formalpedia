-- Prove2me | Theorems.hex_fd.hex_9a.Thm_P2M_GlobalTheory_PrismS_IoDescent__root_sub_not_unit_93d88f793a4b
-- name    : P2M_GlobalTheory_PrismS_IoDescent__root_sub_not_unit_93d88f793a4b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:42:39.153778+00:00
-- url     : https://prove2.me/theorems/fd9a5d6e-1168-5540-a219-17ed8f54d1ab
-- title:
--   P2 M Global Theory Prism S Io Descent  root sub not unit 93d88f793a4b: P2 M Global Theory Prism S Io Descent  root sub not unit 93d88f793a4b
-- statement:
--   The P2 M Global Theory Prism S Io Descent  root sub not unit 93d88f793a4b construction uses the P2 M Global Theory Prism S Io Descent  root sub not unit 93d88f793a4b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsWachInclusionPowerSeriesIntoOneTmulAinf.lean#L112-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsWachInclusionPowerSeriesIntoOneTmulAinf.lean#L112-L117

import Mathlib
import Definitions.hex_88.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EmbWInjective
import Definitions.hex_6e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedIntegersTensorEqLetterwiseProductAinf
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_79.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWachInclusionPowerSeriesIntoOneTmulAinf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Prism GlobalTheory.PrismS
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PrismS GlobalTheory.PrismS.IoDescent
variable {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_PrismS_IoDescent__root_sub_not_unit_93d88f793a4b {P : LocPrime l} (AI : LocAinf l P) (s : ℕ) : ¬ IsUnit (AI.εroot s - 1) := by sorry

alias «GlobalTheory».«PrismS».«IoDescent».«εroot_sub_not_unit» := P2M_GlobalTheory_PrismS_IoDescent__root_sub_not_unit_93d88f793a4b
