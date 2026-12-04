-- Prove2me | Theorems.hex_f2.hex_88.Thm_Formalism_FourierDecayAlt_P_PartialBesselProperness_isOpen_dminNe
-- name    : Formalism.FourierDecayAlt.P.PartialBesselProperness.isOpen_dminNe
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:52:09.591079+00:00
-- url     : https://prove2.me/theorems/f2889120-73cc-58d7-88a9-e006b8c5b337
-- title:
--   Partial Bessel Properness: is Open dmin Ne
-- statement:
--   The Partial Bessel Properness construction uses the is Open dmin Ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IsOpenDminNe.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IsOpenDminNe.lean#L20-L22

import Definitions.hex_f3.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocOfSmoothOnH
import Definitions.hex_f3.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VLetZeroNear
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_1e.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralIdentities
import Definitions.hex_c4.hex_e8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenDminNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PartialBesselProperness
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k n : ℕ}

theorem Formalism.FourierDecayAlt.P.PartialBesselProperness.isOpen_dminNe (z z' : Fin (2 * n + k + 1) → ℂ) (i : ℕ) (hi : i ≤ n) :
    IsOpen {g : Q.Mx k n | Dmin k n z z' g ⟨i, by omega⟩ ≠ 0} := by sorry
