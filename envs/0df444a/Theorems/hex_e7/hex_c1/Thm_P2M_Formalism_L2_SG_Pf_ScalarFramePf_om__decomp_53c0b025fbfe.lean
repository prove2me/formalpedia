-- Prove2me | Theorems.hex_e7.hex_c1.Thm_P2M_Formalism_L2_SG_Pf_ScalarFramePf_om__decomp_53c0b025fbfe
-- name    : P2M_Formalism_L2_SG_Pf_ScalarFramePf_om__decomp_53c0b025fbfe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:57:44.726053+00:00
-- url     : https://prove2.me/theorems/e7c15246-382c-54a2-a204-3fc561a8c847
-- title:
--   P2 M Formalism L2 SG Pf Scalar Frame Pf om  decomp 53c0b025fbfe: P2 M Formalism L2 SG Pf Scalar Frame Pf om  decomp 53c0b025fbfe
-- statement:
--   The P2 M Formalism L2 SG Pf Scalar Frame Pf om  decomp 53c0b025fbfe construction uses the P2 M Formalism L2 SG Pf Scalar Frame Pf om  decomp 53c0b025fbfe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFramePfI.lean#L47-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFramePfI.lean#L47-L51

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

theorem P2M_Formalism_L2_SG_Pf_ScalarFramePf_om__decomp_53c0b025fbfe (u v : Fin (D.R.rS + 1) → (VS D).V) :
    Gom' u v - GDl u v D.R.rS • v (Fin.last _) ∈ Xs (S := VS D) v := by sorry

alias «Formalism».«L2».«SG».«Pf».«ScalarFramePf».«om'_decomp» := P2M_Formalism_L2_SG_Pf_ScalarFramePf_om__decomp_53c0b025fbfe
