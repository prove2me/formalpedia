-- Prove2me | Theorems.hex_fe.hex_9a.Thm_P2M_Formalism_L2_SG_NormCut_incl_sum__ca0ceda8aaef
-- name    : P2M_Formalism_L2_SG_NormCut_incl_sum__ca0ceda8aaef
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:56:54.988765+00:00
-- url     : https://prove2.me/theorems/fe9ad1c7-4ff0-52d3-a9a8-33e4f9d59e46
-- title:
--   P2 M Formalism L2 SG Norm Cut incl sum  ca0ceda8aaef: P2 M Formalism L2 SG Norm Cut incl sum  ca0ceda8aaef
-- statement:
--   The P2 M Formalism L2 SG Norm Cut incl sum  ca0ceda8aaef construction uses the P2 M Formalism L2 SG Norm Cut incl sum  ca0ceda8aaef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/AdmNPf.lean#L89-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/AdmNPf.lean#L89-L92

import Mathlib
import Definitions.hex_50.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HermitianModuleBetaCongruence
import Definitions.hex_ed.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_AdmNPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.Pf.unitaryCongruence
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NormCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)

theorem P2M_Formalism_L2_SG_NormCut_incl_sum__ca0ceda8aaef {ι : Type} (t : Finset ι) (x : ι → Fin X.B.I.n → X.B.I.E) :
    incl X.B.I (∑ j ∈ t, x j) = ∑ j ∈ t, incl X.B.I (x j) := by sorry

alias «Formalism».«L2».«SG».«NormCut».«incl_sum'» := P2M_Formalism_L2_SG_NormCut_incl_sum__ca0ceda8aaef
