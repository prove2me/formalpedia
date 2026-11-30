-- Prove2me | Theorems.hex_f5.hex_f5.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_l_mem_maxOL
-- name    : Formalism.MainNotions.N.Pv.LocalLengthBound.l_mem_maxOL
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:11:19.143236+00:00
-- url     : https://prove2.me/theorems/f5f56f3c-f761-5659-b322-f12b7d0e10f2
-- title:
--   Local Length Bound: l mem max OL
-- statement:
--   The Local Length Bound construction uses the l mem max OL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/LMemMaxOL.lean#L12-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/LMemMaxOL.lean#L12-L27

import Mathlib
import Definitions.hex_b3.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExpCritPOf
import Definitions.hex_28.hex_ba.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_LemKD
import Definitions.hex_2b.hex_0a.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_LMemMaxOL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc

theorem Formalism.MainNotions.N.Pv.LocalLengthBound.l_mem_maxOL {l : ℕ} [Fact l.Prime] (P : LocPrime l) (LL : FinExt l) [IsLocalRing ↥(OL LL)] :
    ((l : ℕ) : ↥(OL LL)) ∈ IsLocalRing.maximalIdeal ↥(OL LL) := by sorry
