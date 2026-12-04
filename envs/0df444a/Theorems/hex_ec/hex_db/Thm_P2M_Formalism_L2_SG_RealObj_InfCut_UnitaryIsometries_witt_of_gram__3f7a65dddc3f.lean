-- Prove2me | Theorems.hex_ec.hex_db.Thm_P2M_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_witt_of_gram__3f7a65dddc3f
-- name    : P2M_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_witt_of_gram__3f7a65dddc3f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:36:54.309869+00:00
-- url     : https://prove2.me/theorems/ecdb6c52-e021-5116-9da3-66141bb949fb
-- title:
--   P2 M Formalism L2 SG Real Obj Inf Cut Unitary Isometries witt of gram  3f7a65dddc3f: P2 M Formalism L2 SG Real Obj Inf Cut Unitary Isometries witt of gram  3f7a65dddc3f
-- statement:
--   The P2 M Formalism L2 SG Real Obj Inf Cut Unitary Isometries witt of gram  3f7a65dddc3f construction uses the P2 M Formalism L2 SG Real Obj Inf Cut Unitary Isometries witt of gram  3f7a65dddc3f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/HermitianZZEqNeg.lean#L19-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/HermitianZZEqNeg.lean#L19-L32

import Mathlib
import Definitions.hex_ca.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UnitaryIsometries
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_00.hex_37.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HermitianZZEqNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
variable {n r : ℕ} (ε : Fin n → Bool)

theorem P2M_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_witt_of_gram__3f7a65dddc3f {ι : Type*} [Fintype ι] [DecidableEq ι] (x y : ι → Fin n → ℂ)
    (hG : ∀ i j, hJ ε (x i) (x j) = hJ ε (y i) (y j))
    (hnd : (Matrix.of fun i j => hJ ε (x i) (x j)).det ≠ 0) :
    ∃ g : Formalism.REAL.UJ ε, ∀ i, Formalism.MainNotions.S.uMat g *ᵥ x i = y i := by sorry

alias «Formalism».«L2».«SG».«RealObj».«InfCut».«UnitaryIsometries».«witt_of_gram'» := P2M_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_witt_of_gram__3f7a65dddc3f
