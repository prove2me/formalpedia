-- Prove2me | Theorems.hex_eb.hex_4f.Thm_GlobalTheory_LocGL_hasSupport_msupp_of_isL
-- name    : GlobalTheory.LocGL.hasSupport_msupp_of_isL
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:23:30.502863+00:00
-- url     : https://prove2.me/theorems/eb4fd448-29e2-56e0-bab1-652875165ff8
-- title:
--   Loc GL: has Support msupp of is L
-- statement:
--   The Loc GL construction uses the has Support msupp of is L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LanglandsClassificationSupercuspidalSupportMulti.lean#L12-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LanglandsClassificationSupercuspidalSupportMulti.lean#L12-L27

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_3a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LanglandsClassificationSupercuspidalSupportMulti
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Published
open GlobalTheory GlobalTheory.LocGL

theorem GlobalTheory.LocGL.hasSupport_msupp_of_isL (hZ : ZelevinskyPolynomialRing) (k : Type) [Field k] [ValuativeRel k]
    [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k] (𝔪 : Multiset (Segment k)) (x : IrrGL k)
    (h : IsL 𝔪 x.rep) : HasSupport x.rep (msupp 𝔪) := by sorry
