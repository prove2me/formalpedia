-- Prove2me | Theorems.hex_fd.hex_60.Thm_P2M_Formalism_L2_SG_Pf_ScalarFramePf_om__loc_96f541611263
-- name    : P2M_Formalism_L2_SG_Pf_ScalarFramePf_om__loc_96f541611263
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T18:27:27.926671+00:00
-- url     : https://prove2.me/theorems/fd601574-128f-5d1e-b004-4a6853140069
-- title:
--   P2 M Formalism L2 SG Pf Scalar Frame Pf om  loc 96f541611263: P2 M Formalism L2 SG Pf Scalar Frame Pf om  loc 96f541611263
-- statement:
--   The P2 M Formalism L2 SG Pf Scalar Frame Pf om  loc 96f541611263 construction uses the P2 M Formalism L2 SG Pf Scalar Frame Pf om  loc 96f541611263 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFramePfA.lean#L204-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFramePfA.lean#L204-L216

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc ValuativeRel
variable {D : D7}
variable (Z : LocDat D) (p : PlF D)

theorem P2M_Formalism_L2_SG_Pf_ScalarFramePf_om__loc_96f541611263 (u v : Fin (D.R.rS + 1) → (VS D).V) (c c' : Fin (D.R.rS + 1) → (D.s.atP p).Ep) :
    (locH Z p).om' (fun a => c a • baseChange₂ D p (u a)) (fun b => c' b • baseChange₂ D p (v b)) =
      ((∏ j, c' j) * ∏ j ∈ Finset.univ.erase (Fin.last _), (Z.M p).L.cj (c j)) • baseChange₂ D p (Gom' u v) := by sorry

alias «Formalism».«L2».«SG».«Pf».«ScalarFramePf».«om'_loc» := P2M_Formalism_L2_SG_Pf_ScalarFramePf_om__loc_96f541611263
