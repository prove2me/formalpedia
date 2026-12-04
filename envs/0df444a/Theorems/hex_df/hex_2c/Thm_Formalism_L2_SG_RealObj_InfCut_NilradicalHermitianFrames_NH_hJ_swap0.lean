-- Prove2me | Theorems.hex_df.hex_2c.Thm_Formalism_L2_SG_RealObj_InfCut_NilradicalHermitianFrames_NH_hJ_swap0
-- name    : Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.NH.hJ_swap0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:43:15.056602+00:00
-- url     : https://prove2.me/theorems/df2cb645-f64e-548e-a803-d1f974609203
-- title:
--   NH: h J swap0
-- statement:
--   The NH construction uses the h J swap0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SynthesizedVectorZPairing.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SynthesizedVectorZPairing.lean#L30-L31

import Mathlib
import Definitions.hex_93.hex_35.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormSqLine
import Definitions.hex_3a.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SynthesizedVectorZPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.NH
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting Formalism.REAL Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames
variable {n r k : ℕ} (ε : Fin n → Bool)
variable {ε}

theorem Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.NH.hJ_swap0 {x y : Fin n → ℂ} (h : hJ ε x y = 0) : hJ ε y x = 0 := by sorry
