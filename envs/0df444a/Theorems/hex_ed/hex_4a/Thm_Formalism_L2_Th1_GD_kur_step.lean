-- Prove2me | Theorems.hex_ed.hex_4a.Thm_Formalism_L2_Th1_GD_kur_step
-- name    : Formalism.L2.Th1.GD.kur_step
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T08:16:46.698105+00:00
-- url     : https://prove2.me/theorems/ed4aa600-31fc-503c-a7c3-99b90fb45d24
-- title:
--   GD: kur step
-- statement:
--   The GD construction uses the kur step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/Inertia.lean#L54-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/Inertia.lean#L54-L62

import Definitions.hex_fa.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementE
import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_4f.hex_9e.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_Inertia
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
variable {p : ℕ} [hp : Fact p.Prime]

theorem Formalism.L2.Th1.GD.kur_step {a : ℂ_[p]} (ha : a ∈ MaximalUnramifiedExtension p) (m : ℤ) (h : ‖a‖ < ‖(p : ℂ_[p])‖ ^ m) :
    ‖a‖ ≤ ‖(p : ℂ_[p])‖ ^ (m + 1) := by sorry
