-- Prove2me | Theorems.hex_e8.hex_eb.Thm_DiscreteGroups_sglob_DzType_tr_match
-- name    : DiscreteGroups.sglob.DzType.tr_match
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:39:09.290433+00:00
-- url     : https://prove2.me/theorems/e8ebecf7-f1f2-5304-b445-8882740eb0a8
-- title:
--   Dz Type: tr match
-- statement:
--   The Dz Type construction uses the tr match property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGalTR.lean#L18-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGalTR.lean#L18-L39

import Mathlib
import Definitions.hex_13.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzMatchCut
import Definitions.hex_fb.hex_31.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalRes
import Definitions.hex_14.hex_d8.Def_Development_DiscreteGroups_GlobalIrreducibility_DzTame
import Definitions.hex_13.hex_1b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzNormV
import Definitions.hex_9a.hex_d6.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalTR
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq
  GlobalTheory.PRep GlobalTheory.SplitWeil Module
set_option linter.all false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem DiscreteGroups.sglob.DzType.tr_match (hTR : TameRec) {L E' Ω : Type} [Field L] [NumberField L] [IsTotallyComplex L] [Field E'] [NumberField E']
    [IsTotallyComplex E'] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω] [Algebra E' Ω] [IsAlgClosure E' Ω]
    (g : ℕ) [Fact g.Prime] (n : ℕ) (A : ValuationSubring Ω)
    (v : HeightOneSpectrum (𝓞 L)) (hv : IsPlaceOver A v) (w' : HeightOneSpectrum (𝓞 E')) (h' : IsPlaceOver A w')
    (hgv : ((g : ℕ) : 𝓞 L) ∈ v.asIdeal) (hgv2 : ((g : ℕ) : 𝓞 L) ∉ v.asIdeal ^ 2)
    (hgw : ((g : ℕ) : 𝓞 E') ∈ w'.asIdeal) (hgw2 : ((g : ℕ) : 𝓞 E') ∉ w'.asIdeal ^ 2)
    (hvN : normV v = g ^ n) (hwN : normV w' = g ^ n)
    (aL : Weil hv →* (v.adicCompletion L)ˣ) (haL : IsLocalArtin hv aL)
    (a' : Weil h' →* (w'.adicCompletion E')ˣ) (ha' : IsLocalArtin h' a')
    (π : Ω) (hπ : π ^ (g ^ n - 1) = (g : Ω))
    (t : Ine (F := L) A) (t' : Ine (F := E') A) (htt : ∀ z : Ω, (t : G L Ω) z = (t' : G E' Ω) z)
    (y : 𝓞 L) (hy : Valued.v ((aL (ineIncl hv t) : v.adicCompletion L) - algebraMap L (v.adicCompletion L) (y : L)) < 1)
    (x : 𝓞 E') (hx : Valued.v ((a' (ineIncl h' t') : w'.adicCompletion E') -
      algebraMap E' (w'.adicCompletion E') (x : E')) < 1) :
    A.valuation (algebraMap L Ω (y : L) - algebraMap E' Ω (x : E')) < 1 := by sorry
