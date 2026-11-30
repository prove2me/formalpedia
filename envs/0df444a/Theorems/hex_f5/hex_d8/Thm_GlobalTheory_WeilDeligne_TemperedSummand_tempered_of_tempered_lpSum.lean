-- Prove2me | Theorems.hex_f5.hex_d8.Thm_GlobalTheory_WeilDeligne_TemperedSummand_tempered_of_tempered_lpSum
-- name    : GlobalTheory.WeilDeligne.TemperedSummand.tempered_of_tempered_lpSum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:54:23.430135+00:00
-- url     : https://prove2.me/theorems/f5d897ed-f206-522f-86a2-b32d788d1c6a
-- title:
--   Tempered Summand: tempered of tempered lp Sum
-- statement:
--   The Tempered Summand construction uses the tempered of tempered lp Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TemperedOfTemperedLpSum.lean#L39-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TemperedOfTemperedLpSum.lean#L39-L50

import Mathlib
import Definitions.hex_62.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictHomApply
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_c2.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TemperedOfTemperedLpSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.PrimDecomp GlobalTheory.LocLanglands
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.TemperedSummand

theorem GlobalTheory.WeilDeligne.TemperedSummand.tempered_of_tempered_lpSum : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω]
    [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E))
    (h : IsPlaceOver A w) (x y : WD h), (x.lpSum y).tempered → y.tempered := by sorry
