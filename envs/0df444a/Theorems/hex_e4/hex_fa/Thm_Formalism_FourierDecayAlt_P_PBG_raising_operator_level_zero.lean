-- Prove2me | Theorems.hex_e4.hex_fa.Thm_Formalism_FourierDecayAlt_P_PBG_raising_operator_level_zero
-- name    : Formalism.FourierDecayAlt.P.PBG.raising_operator_level_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T02:00:36.010013+00:00
-- url     : https://prove2.me/theorems/e4fa4708-d207-4759-8755-1357a961a9ee
-- title:
--   PBG: raising operator level zero
-- statement:
--   The PBG construction uses the raising operator level zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BaseIndexConstantInjective.lean#L92-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BaseIndexConstantInjective.lean#L92-L102

import Definitions.hex_cd.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGLet
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_94.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstExpansionIdentity
import Definitions.hex_c2.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondExpansionIdentity
import Definitions.hex_37.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BaseIndexConstantInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.Qx5 Formalism.FourierDecayAlt.P.Qx2
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Set (Q.Mx k r)}

theorem Formalism.FourierDecayAlt.P.PBG.raising_operator_level_zero (hD : IsOpen D) (m : ℕ) (hm : m ≤ r) (u : ℂ) (v : VS k r 0 D E) (g : Q.Mx k r)
    (hg : g ∈ Q.Glev k r 0 ∩ D) :
    C3.AAop k r m hm u (v : Q.Mx k r → E) g = ((C3.AAx k r (E0 (E := E) hD) (xi0 g) m hm u) v : Q.Mx k r → E) g := by sorry
