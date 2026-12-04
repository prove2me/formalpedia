-- Prove2me | Theorems.hex_fb.hex_f3.Thm_Formalism_L2_SG_Pf_AtPt_cell_decomp
-- name    : Formalism.L2.SG.Pf.AtPt.cell_decomp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:46:49.112102+00:00
-- url     : https://prove2.me/theorems/fbf35520-fe0b-5f06-b0f5-f9afc5c228e3
-- title:
--   At Pt: cell decomp
-- statement:
--   The At Pt construction uses the cell decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L453-L460
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L453-L460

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
variable {D : D7}

theorem Formalism.L2.SG.Pf.AtPt.cell_decomp (Y : TermTie D) {u u' : D.what₂.Word} (γ : D.s.Term u u') (hG : D.s.Gterm γ ≠ 0)
    (hrel : D.s.relevant γ) :
    ∃ L U : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) D.host.E, IsLo L ∧ IsUp U ∧
      ZhatL (Y.fl γ) (Y.fl' γ) * Sg D.host.E D.R.rS = L * ptMat (D.s.ptOf γ) * U := by sorry
