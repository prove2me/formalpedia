-- Prove2me | Theorems.hex_e1.hex_fb.Thm_GlobalTheory_TopSteps_CharAllCoef_exists_mapH1_eq
-- name    : GlobalTheory.TopSteps.CharAllCoef.exists_mapH1_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:04:47.987136+00:00
-- url     : https://prove2.me/theorems/e1fb9383-f4a1-5871-b79f-3f66be98bcdd
-- title:
--   Char All Coef: exists map H1 eq
-- statement:
--   The Char All Coef construction uses the exists map H1 eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsLocallyConstantTwCoef.lean#L16-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsLocallyConstantTwCoef.lean#L16-L47

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodCoefficientRingPadicIntegersFinExt
import Definitions.hex_91.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocallyConstantTwCoef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
open ReciprocityTheory.Def (Z1 H1)
open GlobalTheory GlobalTheory.TopSteps GlobalTheory.TopSteps.CharAllCoef
variable {O G : Type} [CommRing O] [Group G] [TopologicalSpace G]

theorem GlobalTheory.TopSteps.CharAllCoef.exists_mapH1_eq {M' M M'' : Type} [AddCommGroup M'] [Module O M'] [AddCommGroup M] [Module O M]
    [AddCommGroup M''] [Module O M''] {π' : Representation O G M'} {π : Representation O G M}
    {π'' : Representation O G M''} (f : M' →ₗ[O] M) (hf : ∀ g m, f (π' g m) = π g (f m))
    (q : M →ₗ[O] M'') (hq : ∀ g m, q (π g m) = π'' g (q m)) (hfi : Function.Injective f)
    (hqs : Function.Surjective q) (hex : Function.Exact f q)
    (hlc : ∀ m, IsLocallyConstant fun g => π g m) (c : H1 π ⊤) (hc : mapH1 q hq c = 0) :
    ∃ c₀ : H1 π' ⊤, mapH1 f hf c₀ = c := by sorry
