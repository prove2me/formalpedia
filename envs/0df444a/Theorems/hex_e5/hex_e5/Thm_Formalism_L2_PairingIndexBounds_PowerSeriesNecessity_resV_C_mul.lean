-- Prove2me | Theorems.hex_e5.hex_e5.Thm_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_resV_C_mul
-- name    : Formalism.L2.PairingIndexBounds.PowerSeriesNecessity.resV_C_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:45:16.032472+00:00
-- url     : https://prove2.me/theorems/e5e5584d-59b2-5c1e-b9ee-86c748c7c7c9
-- title:
--   Power Series Necessity: res V C mul
-- statement:
--   The Power Series Necessity construction uses the res V C mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/PendingAdmissibility/LocalFDerivAdmissibility/AdmRed.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/PendingAdmissibility/LocalFDerivAdmissibility/AdmRed.lean#L11-L17

import Definitions.hex_b9.hex_55.Def_Formalism_LocalToGlobal_PairingIndexBounds_PendingAdmissibility_LocalFDerivAdmissibility_RepRed
import Definitions.hex_6c.hex_89.Def_Formalism_LocalToGlobal_PairingIndexBounds_PendingAdmissibility_LocalFDerivAdmissibility_AdmRed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
variable {p : ℕ} [Fact p.Prime]

theorem Formalism.L2.PairingIndexBounds.PowerSeriesNecessity.resV_C_mul {ι κ R : Type} [CommSemiring R] (f : κ → ι) (c : R) (Th : MvPowerSeries ι R) :
    resV f (MvPowerSeries.C c * Th) = MvPowerSeries.C c * resV f Th := by sorry
