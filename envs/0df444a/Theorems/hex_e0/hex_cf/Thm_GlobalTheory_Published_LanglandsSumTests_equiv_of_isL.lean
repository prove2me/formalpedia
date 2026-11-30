-- Prove2me | Theorems.hex_e0.hex_cf.Thm_GlobalTheory_Published_LanglandsSumTests_equiv_of_isL
-- name    : GlobalTheory.Published.LanglandsSumTests.equiv_of_isL
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:12:30.765303+00:00
-- url     : https://prove2.me/theorems/e0cfc19c-e6c7-5c5c-9b54-5d7496b2d9a3
-- title:
--   Langlands Sum Tests: equiv of is L
-- statement:
--   The Langlands Sum Tests construction uses the equiv of is L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/NonemptyEquivParIndZero.lean#L79-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/NonemptyEquivParIndZero.lean#L79-L88

import Mathlib
import Definitions.hex_db.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsSumMultiplicityOne_ba179bc8104ed7c4
import Definitions.hex_ec.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivProdIrrZero
import Definitions.hex_cb.hex_40.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NonemptyEquivParIndZero_c8508f005ecf5534
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.LocGL.ProjLine Matrix
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.LanglandsSumTests
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {χ : kˣ →* ℂˣ}

theorem GlobalTheory.Published.LanglandsSumTests.equiv_of_isL (hχ : IsSmoothChar χ) {V : Type} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (GL (Fin 2) k) V} (H : IsL ({Segment.single _ (IrrGL.isCusp_ofChar χ hχ)} +
      {Segment.single _ ((IrrGL.isCusp_ofChar χ hχ).nu 1)}) π) :
    Nonempty (π.Equiv (detRep (Fin 2) (χ * absPow k (1 / 2)))) := by sorry
