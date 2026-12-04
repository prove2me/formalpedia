-- Prove2me | Theorems.hex_ea.hex_32.Thm_Formalism_L2_SG_Pf_ScalarFramePf_bcP_mem_X
-- name    : Formalism.L2.SG.Pf.ScalarFramePf.bcP_mem_X
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T18:30:58.963161+00:00
-- url     : https://prove2.me/theorems/ea3262ae-538c-50a8-8657-0c432b28d2dd
-- title:
--   Scalar Frame Pf: bc P mem X
-- statement:
--   The Scalar Frame Pf construction uses the bc P mem X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFramePfB.lean#L143-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFramePfB.lean#L143-L160

import Mathlib
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
import Definitions.hex_2b.hex_c3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfB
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
variable {D : D7} (Z : LocDat D) (p : PlF D)

theorem Formalism.L2.SG.Pf.ScalarFramePf.bcP_mem_X (u : Fin (D.R.rS + 1) → (VS D).V) (c : Fin (D.R.rS + 1) → (D.s.atP p).Ep)
    (hc : ∀ a, IsUnit (c a)) {x : (VS D).V}
    (hx : x ∈ Submodule.span D.host.E (Set.range fun a : Fin D.R.rS => u a.castSucc)) :
    baseChange₂ D p x ∈ (locH Z p).X (fun a => c a • baseChange₂ D p (u a)) := by sorry
