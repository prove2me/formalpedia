-- Prove2me | Theorems.hex_ea.hex_90.Thm_GlobalTheory_DecLocal_exists_place_below
-- name    : GlobalTheory.DecLocal.exists_place_below
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:37:29.150424+00:00
-- url     : https://prove2.me/theorems/ea905ac3-bec7-5d6d-9118-9db21c848870
-- title:
--   Dec Local: exists place below
-- statement:
--   The Dec Local construction uses the exists place below property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DecompositionGroupEquivLocalGaloisGroup.lean#L18-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DecompositionGroupEquivLocalGaloisGroup.lean#L18-L36

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_2b.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CompletionDegrees_MemSpanLIff
import Definitions.hex_47.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CompletionDegrees_MemIntegralClosureIffMemBall
import Definitions.hex_cc.hex_09.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CompletionDegrees_ExistsDen
import Definitions.hex_6e.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CompletionDegrees_IsEquivAdicAbvNormAbv
import Definitions.hex_aa.hex_dd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CompletionDegrees_SpanLIsMaximal
import Definitions.hex_bb.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDecompositionGroupEquivPadicGaloisStatement
import Definitions.hex_1f.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalInertiaIffMemPlaceInertiaStatement
import Definitions.hex_2a.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecompositionGroupEquivLocalGaloisGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DecLocal
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial

theorem GlobalTheory.DecLocal.exists_place_below : ∀ {p : ℕ} [Fact p.Prime] {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    (A : ValuationSubring Ω), A.valuation (p : Ω) < 1 →
    ∃ w : HeightOneSpectrum (𝓞 F), w ∈ Formalism.BasicNotions.placesOver F p ∧ IsPlaceOver A w := by sorry
