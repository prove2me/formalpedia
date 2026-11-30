-- Prove2me | Theorems.hex_e8.hex_d9.Thm_Formalism_L2_KerInert_Jet_hur_prod
-- name    : Formalism.L2.KerInert.Jet.hur_prod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:35:26.816116+00:00
-- url     : https://prove2.me/theorems/e8d9d992-f725-5444-95a3-022fb232dc79
-- title:
--   Jet: hur prod
-- statement:
--   The Jet construction uses the hur prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/HurwitzSubstituteTwoSeries.lean#L209-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/HurwitzSubstituteTwoSeries.lean#L209-L216

import Mathlib
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_3b.hex_21.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementZ
import Definitions.hex_d1.hex_71.Def_Formalism_LocalToGlobal_InertKernelTheory_Adm11OfBeProp
import Definitions.hex_89.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EnInParamKProd
import Definitions.hex_44.hex_75.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_WittTeichmullerRoot
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_88.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_DegreeLeOfMemAntidiagonal
import Definitions.hex_4c.hex_7f.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_HurwitzSubstituteTwoSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Jet
open MvPowerSeries Finset
variable {K : Type*} [Field K] {σ : Type*}
variable (R : Subring K)

theorem Formalism.L2.KerInert.Jet.hur_prod [DecidableEq σ] {α : Type*} (s : Finset α) (f : α → MvPowerSeries σ K)
    (h : ∀ a ∈ s, Hur R (f a)) : Hur R (∏ a ∈ s, f a) := by sorry
