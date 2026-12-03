-- Prove2me | Theorems.hex_e0.hex_d3.Thm_Formalism_L2_SG_Pf_AtPt_nu_eq
-- name    : Formalism.L2.SG.Pf.AtPt.nu_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:58:01.787337+00:00
-- url     : https://prove2.me/theorems/e0d32214-33bd-5a86-bf1f-5957dae6e9e1
-- title:
--   At Pt: nu eq
-- statement:
--   The At Pt construction uses the nu eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L427-L432
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L427-L432

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AtPt
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Type} [Zero K] {r : ℕ}

theorem Formalism.L2.SG.Pf.AtPt.nu_eq (w : Point K (r + 1)) (a : Fin (r + 1)) :
    nu r (1 + pSt w.1 a.val) (1 + pSt w.1 a.val + pSz w.1 a.val - 1) = (r - a.val) + (r - (sgF w a).val) := by sorry
