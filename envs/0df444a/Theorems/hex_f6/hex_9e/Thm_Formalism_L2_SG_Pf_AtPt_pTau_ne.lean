-- Prove2me | Theorems.hex_f6.hex_9e.Thm_Formalism_L2_SG_Pf_AtPt_pTau_ne
-- name    : Formalism.L2.SG.Pf.AtPt.pTau_ne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:47:29.839153+00:00
-- url     : https://prove2.me/theorems/f69e2b40-bb08-583a-8e72-32e8a6c5725e
-- title:
--   At Pt: p Tau ne
-- statement:
--   The At Pt construction uses the p Tau ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L55-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L55-L65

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

theorem Formalism.L2.SG.Pf.AtPt.pTau_ne {K : Type*} [Zero K] (bs : List (K × ℕ)) (hbs : ∀ b ∈ bs, b.1 ≠ 0)
    (i : ℕ) (h : i < (bs.map Prod.snd).sum) : pTau bs i ≠ 0 := by sorry
