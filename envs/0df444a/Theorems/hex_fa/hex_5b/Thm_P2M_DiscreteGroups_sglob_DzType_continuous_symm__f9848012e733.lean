-- Prove2me | Theorems.hex_fa.hex_5b.Thm_P2M_DiscreteGroups_sglob_DzType_continuous_symm__f9848012e733
-- name    : P2M_DiscreteGroups_sglob_DzType_continuous_symm__f9848012e733
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:52:50.093786+00:00
-- url     : https://prove2.me/theorems/fa5b3ffd-444e-5638-9da4-b2d5be2f18b9
-- title:
--   P2 M Discrete Groups sglob Dz Type continuous symm  f9848012e733: P2 M Discrete Groups sglob Dz Type continuous symm  f9848012e733
-- statement:
--   The P2 M Discrete Groups sglob Dz Type continuous symm  f9848012e733 construction uses the P2 M Discrete Groups sglob Dz Type continuous symm  f9848012e733 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/ExistsEqMulShiftToCircle.lean#L53-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/ExistsEqMulShiftToCircle.lean#L53-L57

import Mathlib
import Definitions.hex_13.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzMatchCut
import Definitions.hex_fa.hex_7f.Def_GroundTheory_LocalFields_LocalFourierPadic
import Definitions.hex_4d.hex_0b.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsEqMulShiftToCircle
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem P2M_DiscreteGroups_sglob_DzType_continuous_symm__f9848012e733 {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {g : ℕ}
    [Fact g.Prime] (i : ℚ_[g] ≃+* w.adicCompletion E) (hi : Continuous i) : Continuous i.symm := by sorry

alias «DiscreteGroups».«sglob».«DzType».«continuous_symm'» := P2M_DiscreteGroups_sglob_DzType_continuous_symm__f9848012e733
