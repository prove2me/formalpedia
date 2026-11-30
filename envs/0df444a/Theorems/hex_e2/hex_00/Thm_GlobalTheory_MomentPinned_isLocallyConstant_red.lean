-- Prove2me | Theorems.hex_e2.hex_00.Thm_GlobalTheory_MomentPinned_isLocallyConstant_red
-- name    : GlobalTheory.MomentPinned.isLocallyConstant_red
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:56:46.252538+00:00
-- url     : https://prove2.me/theorems/e2006540-9ad4-5515-805d-0de38893f597
-- title:
--   Moment Pinned: is Locally Constant red
-- statement:
--   The Moment Pinned construction uses the is Locally Constant red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EqOnPadicIntOfEqOnNaturalsMoment.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EqOnPadicIntOfEqOnNaturalsMoment.lean#L20-L26

import Mathlib
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_64.hex_42.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqOnPadicIntOfEqOnNaturalsMoment
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open GlobalTheory GlobalTheory.MomentPinned

theorem GlobalTheory.MomentPinned.isLocallyConstant_red {p : ℕ} [Fact p.Prime] (r n : ℕ) :
    IsLocallyConstant (fun a : Fin r → ℤ_[p] => fun i => PadicInt.toZModPow n (a i)) := by sorry
