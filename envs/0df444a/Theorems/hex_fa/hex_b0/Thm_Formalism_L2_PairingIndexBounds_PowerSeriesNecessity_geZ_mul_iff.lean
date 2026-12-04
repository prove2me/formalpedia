-- Prove2me | Theorems.hex_fa.hex_b0.Thm_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_geZ_mul_iff
-- name    : Formalism.L2.PairingIndexBounds.PowerSeriesNecessity.geZ_mul_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:45:04.584485+00:00
-- url     : https://prove2.me/theorems/fab0b4ed-6c8a-5a2a-b1c2-ccc156d19307
-- title:
--   Power Series Necessity: ge Z mul iff
-- statement:
--   The Power Series Necessity construction uses the ge Z mul iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/PendingAdmissibility/LocalFDerivAdmissibility/AdmRed.lean#L108-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/PendingAdmissibility/LocalFDerivAdmissibility/AdmRed.lean#L108-L117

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

theorem Formalism.L2.PairingIndexBounds.PowerSeriesNecessity.geZ_mul_iff {c x : ℂ_[p]} (hc : ‖c‖ = 1) : GeZ (c * x) ↔ GeZ x := by sorry
