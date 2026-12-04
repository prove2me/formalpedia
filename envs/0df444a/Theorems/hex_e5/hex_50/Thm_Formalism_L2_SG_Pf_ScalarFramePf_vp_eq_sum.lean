-- Prove2me | Theorems.hex_e5.hex_50.Thm_Formalism_L2_SG_Pf_ScalarFramePf_vp_eq_sum
-- name    : Formalism.L2.SG.Pf.ScalarFramePf.vp_eq_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T18:30:58.702409+00:00
-- url     : https://prove2.me/theorems/e550ef92-09e3-5253-b462-3f5917741d44
-- title:
--   Scalar Frame Pf: vp eq sum
-- statement:
--   The Scalar Frame Pf construction uses the vp eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFramePfB.lean#L63-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFramePfB.lean#L63-L65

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

theorem Formalism.L2.SG.Pf.ScalarFramePf.vp_eq_sum (v : Vp D p) : v = ∑ i, v i • baseChange₂ D p ((VS D).frame i) := by sorry
