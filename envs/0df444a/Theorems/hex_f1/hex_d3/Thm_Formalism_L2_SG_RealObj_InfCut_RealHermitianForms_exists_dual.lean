-- Prove2me | Theorems.hex_f1.hex_d3.Thm_Formalism_L2_SG_RealObj_InfCut_RealHermitianForms_exists_dual
-- name    : Formalism.L2.SG.RealObj.InfCut.RealHermitianForms.exists_dual
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:44:43.090186+00:00
-- url     : https://prove2.me/theorems/f1d36012-e047-5b15-8c43-3e0757494de5
-- title:
--   Real Hermitian Forms: exists dual
-- statement:
--   The Real Hermitian Forms construction uses the exists dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RealHermitianForms.lean#L131-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RealHermitianForms.lean#L131-L161

import Mathlib
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_e8.hex_d2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RealHermitianForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.RealHermitianForms
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting Formalism.MainNotions.S
variable {n : ℕ} (ε : Fin n → Bool)

theorem Formalism.L2.SG.RealObj.InfCut.RealHermitianForms.exists_dual {m : ℕ} (f : Fin m → Fin n → ℂ) (hf : LinearIndependent ℂ f) (y : Fin m → ℂ) :
    ∃ w : Fin n → ℂ, ∀ b, hJ ε w (f b) = y b := by sorry
