-- Prove2me | Theorems.hex_e0.hex_58.Thm_Ysupp_hasSupport_of_isSubquotient_prodIrr
-- name    : Ysupp.hasSupport_of_isSubquotient_prodIrr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:12:30.824149+00:00
-- url     : https://prove2.me/theorems/e058917c-be2c-5d20-a5a3-3d17517a2117
-- title:
--   Ysupp: has Support of is Subquotient prod Irr
-- statement:
--   The Ysupp construction uses the has Support of is Subquotient prod Irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/PrincipalSeriesSupport/HasSupportOfIsSubquotientProdIrr.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/PrincipalSeriesSupport/HasSupportOfIsSubquotientProdIrr.lean#L18-L22

import Mathlib
import Definitions.hex_65.hex_96.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PrincipalSeriesSupport_PrinSeriesWord
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_a2.hex_25.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PrincipalSeriesSupport_HasSupportOfIsSubquotientProdIrr
import Theorems.hex_29.hex_da.Thm_GlobalTheory_LocGL_SupportRing_hasSupport_of_isSubquotient_prodIrr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult GlobalTheory.SmGL.MultiIrr GlobalTheory.LocGL.SupportRing
open Ysupp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V : Type} [AddCommGroup V] [Module ℂ V]

theorem Ysupp.hasSupport_of_isSubquotient_prodIrr (hP : ProdSupport) {c N : ℕ} {y : Fin c → IrrGL k}
    {hd : ∑ a, (y a).1 = N} {t : Fin c → Multiset (IrrGL k)} (ht : ∀ a, HasSupport (y a).rep (t a))
    {π : Representation ℂ (GL (Fin N) k) V} (hi : π.IsIrreducible) (h : IsSubquotient π (prodIrr y hd)) :
    HasSupport π (∑ a, t a) := by sorry
