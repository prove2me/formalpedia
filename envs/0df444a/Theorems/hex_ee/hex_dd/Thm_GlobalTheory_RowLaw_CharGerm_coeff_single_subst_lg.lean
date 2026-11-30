-- Prove2me | Theorems.hex_ee.hex_dd.Thm_GlobalTheory_RowLaw_CharGerm_coeff_single_subst_lg
-- name    : GlobalTheory.RowLaw.CharGerm.coeff_single_subst_lg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:40:58.851255+00:00
-- url     : https://prove2.me/theorems/eedd1d47-8155-54ed-b502-0fb45255b6d0
-- title:
--   Char Germ: coeff single subst lg
-- statement:
--   The Char Germ construction uses the coeff single subst lg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvExpLinearPartIntegralCharMemIntegralGerm.lean#L26-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvExpLinearPartIntegralCharMemIntegralGerm.lean#L26-L38

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_e8.hex_01.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IntegralGermEqGaugedFormalGroupLawExpIntegral
import Definitions.hex_36.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EqMvExpOfAdditive
import Definitions.hex_af.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MfactMulCoeffMvExpLinear
import Definitions.hex_0a.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvExpLinearPartIntegralCharMemIntegralGerm
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.RowLaw GlobalTheory.RowLaw.CharGerm
open MvPowerSeries GlobalTheory.RowLaw.GermRing GlobalTheory.FormalInv
variable {C : Type} [Field C] {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]
  {Y : RawChart C d I κ} {V : VF C}

theorem GlobalTheory.RowLaw.CharGerm.coeff_single_subst_lg (hY : RLaw Y V) (F : MvPowerSeries κ C) (i : κ) :
    coeff (Finsupp.single i 1) (subst Y.lg F) = coeff (Finsupp.single i 1) F := by sorry
