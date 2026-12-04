-- Prove2me | Theorems.hex_de.hex_77.Thm_P2M_Formalism_L2_SG_Pf_ScalarFramePf_GDl_top__38ffcdd986fb
-- name    : P2M_Formalism_L2_SG_Pf_ScalarFramePf_GDl_top__38ffcdd986fb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:05:57.407617+00:00
-- url     : https://prove2.me/theorems/de77cf55-23c4-5519-90bb-80d6392f5865
-- title:
--   P2 M Formalism L2 SG Pf Scalar Frame Pf GDl top  38ffcdd986fb: P2 M Formalism L2 SG Pf Scalar Frame Pf GDl top  38ffcdd986fb
-- statement:
--   The P2 M Formalism L2 SG Pf Scalar Frame Pf GDl top  38ffcdd986fb construction uses the P2 M Formalism L2 SG Pf Scalar Frame Pf GDl top  38ffcdd986fb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFramePfI.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFramePfI.lean#L21-L24

import Mathlib
import Definitions.hex_b2.hex_d6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfH
import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ScalarFramePf
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem P2M_Formalism_L2_SG_Pf_ScalarFramePf_GDl_top__38ffcdd986fb (u v : Fin (D.R.rS + 1) → (VS D).V) : GDl u v (D.R.rS + 1) = (GZ u v).det := by sorry

alias «Formalism».«L2».«SG».«Pf».«ScalarFramePf».«GDl_top'» := P2M_Formalism_L2_SG_Pf_ScalarFramePf_GDl_top__38ffcdd986fb
