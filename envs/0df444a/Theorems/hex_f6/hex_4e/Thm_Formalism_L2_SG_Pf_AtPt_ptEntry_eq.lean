-- Prove2me | Theorems.hex_f6.hex_4e.Thm_Formalism_L2_SG_Pf_AtPt_ptEntry_eq
-- name    : Formalism.L2.SG.Pf.AtPt.ptEntry_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:57:55.318867+00:00
-- url     : https://prove2.me/theorems/f64eb1d2-5ff3-55b6-b752-ee0b011f4f20
-- title:
--   At Pt: pt Entry eq
-- statement:
--   The At Pt construction uses the pt Entry eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L28-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L28-L35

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
open Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups

theorem Formalism.L2.SG.Pf.AtPt.ptEntry_eq {K : Type*} [Zero K] (bs : List (K × ℕ)) (i j : ℕ) :
    ptEntry bs i j = if j = pSig bs i then pTau bs i else 0 := by sorry
