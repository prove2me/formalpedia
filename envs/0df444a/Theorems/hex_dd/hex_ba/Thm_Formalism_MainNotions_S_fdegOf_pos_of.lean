-- Prove2me | Theorems.hex_dd.hex_ba.Thm_Formalism_MainNotions_S_fdegOf_pos_of
-- name    : Formalism.MainNotions.S.fdegOf_pos_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:42:00.840277+00:00
-- url     : https://prove2.me/theorems/ddbaa743-a504-52f0-8318-ab6328bb032b
-- title:
--   S: fdeg Of pos of
-- statement:
--   The S construction uses the fdeg Of pos of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/DvPosC.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/DvPosC.lean#L39-L42

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_99.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DvPosC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
open Formalism Formalism.MainNotions Formalism.MainNotions.S
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem Formalism.MainNotions.S.fdegOf_pos_of {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hU : IsURepOn (UJset ε) σ)
    {w : H} (hw : w ≠ 0) (μ : Measure (Formalism.REAL.UJ ε)) (hμ : μ.IsOpenPosMeasure)
    (hI : Integrable (fun g => ‖coefOn (ε := ε) σ w w g‖ ^ 2) μ) : 0 < fdegOf μ σ w := by sorry
