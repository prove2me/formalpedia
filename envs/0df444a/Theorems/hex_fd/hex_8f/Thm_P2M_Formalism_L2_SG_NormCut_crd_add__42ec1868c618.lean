-- Prove2me | Theorems.hex_fd.hex_8f.Thm_P2M_Formalism_L2_SG_NormCut_crd_add__42ec1868c618
-- name    : P2M_Formalism_L2_SG_NormCut_crd_add__42ec1868c618
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:01:29.660668+00:00
-- url     : https://prove2.me/theorems/fd8f1d7a-d88e-57f6-8fbb-c87ae7e77f4a
-- title:
--   P2 M Formalism L2 SG Norm Cut crd add  42ec1868c618: P2 M Formalism L2 SG Norm Cut crd add  42ec1868c618
-- statement:
--   The P2 M Formalism L2 SG Norm Cut crd add  42ec1868c618 construction uses the P2 M Formalism L2 SG Norm Cut crd add  42ec1868c618 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/AdmNPf.lean#L64-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/AdmNPf.lean#L64-L66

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

theorem P2M_Formalism_L2_SG_NormCut_crd_add__42ec1868c618 (v w : (VS D).V) : X.crd (v + w) = X.crd v + X.crd w := by sorry

alias «Formalism».«L2».«SG».«NormCut».«crd_add'» := P2M_Formalism_L2_SG_NormCut_crd_add__42ec1868c618
