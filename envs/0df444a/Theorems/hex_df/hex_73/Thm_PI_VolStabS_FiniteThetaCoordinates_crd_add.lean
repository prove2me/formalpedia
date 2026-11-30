-- Prove2me | Theorems.hex_df.hex_73.Thm_PI_VolStabS_FiniteThetaCoordinates_crd_add
-- name    : PI.VolStabS.FiniteThetaCoordinates.crd_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:29:25.69879+00:00
-- url     : https://prove2.me/theorems/df73d5f9-85ad-5687-9420-1971aec6c54c
-- title:
--   Finite Theta Coordinates: crd add
-- statement:
--   The Finite Theta Coordinates construction uses the crd add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/FinTheta.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/FinTheta.lean#L33-L35

import Mathlib
import Definitions.hex_7a.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_VolStabFromSWS
import Definitions.hex_37.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FinTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS PI.VolStabS.FiniteThetaCoordinates
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
open scoped TensorProduct
variable {F E : Type} [Field F] [Field E] [Algebra F E] {d : ℕ} (b : Module.Basis (Fin d) F E)

theorem PI.VolStabS.FiniteThetaCoordinates.crd_add (R : Type) [CommRing R] [Algebra F R] (y z : R ⊗[F] E) (k : Fin d) :
    crd b R (y + z) k = crd b R y k + crd b R z k := by sorry
