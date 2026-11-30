-- Prove2me | Theorems.hex_ef.hex_35.Thm_GlobalTheory_GamFilt_exists_eq_one_add
-- name    : GlobalTheory.GamFilt.exists_eq_one_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T22:53:56.495797+00:00
-- url     : https://prove2.me/theorems/ef358b64-9bf4-403f-92ca-e476fdadc607
-- title:
--   Gam Filt: exists eq one add
-- statement:
--   The Gam Filt construction uses the exists eq one add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GammaActionSubMemSpanPowSucc.lean#L102-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GammaActionSubMemSpanPowSucc.lean#L102-L116

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_77.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaActionSubMemSpanPowSucc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
open GlobalTheory GlobalTheory.GamFilt

theorem GlobalTheory.GamFilt.exists_eq_one_add {l : ℕ} [Fact l.Prime] (P : LocPrime l) (LL : FinExt l) (u : ↥(OL LL))
    (hu : (1 : WithTop ℚ) ≤ P.v LL (algebraMap ↥(OL LL) ↥LL.1 u - 1)) :
    ∃ c : ↥(OL LL), u = 1 + (l : ↥(OL LL)) * c := by sorry
