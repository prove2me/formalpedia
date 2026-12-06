-- Prove2me | Theorems.hex_e3.hex_f6.Thm_DiscreteGroups_sglob_DzType_lpOfChar_congr
-- name    : DiscreteGroups.sglob.DzType.lpOfChar_congr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T20:13:46.254486+00:00
-- url     : https://prove2.me/theorems/e3f6e740-fa6c-5e56-83bf-60267986de06
-- title:
--   Dz Type: lp Of Char congr
-- statement:
--   The Dz Type construction uses the lp Of Char congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGalOne.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGalOne.lean#L32-L35

import Mathlib
import Definitions.hex_71.hex_02.Def_Development_DiscreteGroups_GlobalIrreducibility_GalUnitCompat
import Definitions.hex_a1.hex_1e.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalEig
import Definitions.hex_fa.hex_4d.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalInd
import Definitions.hex_f3.hex_00.Def_Development_DiscreteGroups_GlobalIrreducibility_LpTwistLpTwist
import Definitions.hex_b0.hex_a7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalChi
import Definitions.hex_10.hex_75.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalUnr
import Definitions.hex_4c.hex_df.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsUniformizerValuation
import Definitions.hex_35.hex_32.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalOne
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
  GlobalTheory.PRep GlobalTheory.SplitWeil Module ValuativeRel
set_option linter.all false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem DiscreteGroups.sglob.DzType.lpOfChar_congr {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} (h : IsPlaceOver A w) {χ χ' : Weil h →* ℂˣ} (e : χ = χ')
    (hχ : IsSmooth χ) (hχ' : IsSmooth χ') : WD.lpOfChar h χ hχ = WD.lpOfChar h χ' hχ' := by sorry
