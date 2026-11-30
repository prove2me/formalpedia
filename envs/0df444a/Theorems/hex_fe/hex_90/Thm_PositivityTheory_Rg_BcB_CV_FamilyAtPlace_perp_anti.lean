-- Prove2me | Theorems.hex_fe.hex_90.Thm_PositivityTheory_Rg_BcB_CV_FamilyAtPlace_perp_anti
-- name    : PositivityTheory.Rg.BcB.CV.FamilyAtPlace.perp_anti
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:08:23.523127+00:00
-- url     : https://prove2.me/theorems/fe9001a6-9096-5522-a046-886195c71c96
-- title:
--   Family At Place: perp anti
-- statement:
--   The Family At Place construction uses the perp anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/QuotientVanishing/LocalQuotientIntegrals/PFamAt.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/QuotientVanishing/LocalQuotientIntegrals/PFamAt.lean#L29-L30

import Definitions.hex_d4.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_OneVanish
import Definitions.hex_18.hex_bb.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_PFamAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CV PositivityTheory.Rg.BcB.CV.FamilyAtPlace
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4

theorem PositivityTheory.Rg.BcB.CV.FamilyAtPlace.perp_anti {K : Type} [Field K] (σ : K →+* K) {n : ℕ} {W W' : Submodule K (Fin n → K)} (h : W ≤ W') :
    perp σ W' ≤ perp σ W := by sorry
