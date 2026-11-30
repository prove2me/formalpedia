-- Prove2me | Theorems.hex_f5.hex_fc.Thm_GlobalTheory_frob_dense_off_finite
-- name    : GlobalTheory.frob_dense_off_finite
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:15:55.344131+00:00
-- url     : https://prove2.me/theorems/f5fc141e-2650-5d34-8594-bc24929e00b2
-- title:
--   Global Theory: frob dense off finite
-- statement:
--   The Global Theory construction uses the frob dense off finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobDenseOffFinite.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobDenseOffFinite.lean#L12-L20

import Mathlib
import Definitions.hex_03.hex_bd.Def_Formalism_ConjugateSelfDual_StatementRest
import Definitions.hex_03.hex_05.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_ScaledValuations_ValuationApplyLtOneIff
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_a9.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobDenseOffFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.MainNotions.V
open GlobalTheory
open NumberField IsDedekindDomain

theorem GlobalTheory.frob_dense_off_finite : ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (T : Set (HeightOneSpectrum (𝓞 F))), T.Finite →
    Dense {σ : _root_.Formalism.ConjugateSelfDual.G F Ω | ∃ v : HeightOneSpectrum (𝓞 F), v ∉ T ∧ ∃ A : ValuationSubring Ω,
      _root_.Formalism.ConjugateSelfDual.IsPlaceOver A v ∧ _root_.Formalism.ConjugateSelfDual.IsFrob A (_root_.Formalism.ConjugateSelfDual.normV v) σ} := by sorry
