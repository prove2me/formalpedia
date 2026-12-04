-- Prove2me | Theorems.hex_eb.hex_d2.Thm_Formalism_L2_raw_pow_of_pack
-- name    : Formalism.L2.raw_pow_of_pack
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:43:12.768961+00:00
-- url     : https://prove2.me/theorems/ebd23eaa-3e93-524d-8d98-adba372fca3e
-- title:
--   L2: raw pow of pack
-- statement:
--   The L2 construction uses the raw pow of pack property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/Choice.lean#L198-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/Choice.lean#L198-L213

import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla
import Definitions.hex_5c.hex_cb.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsGoodPlacesEveryConjugate
import Definitions.hex_b1.hex_91.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_Choice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open Formalism Formalism.L2
variable {D : D7} {C : NChoice D} {I : TwIn D} {Av : TwAv D}

theorem Formalism.L2.raw_pow_of_pack {i i' : D.ntw.Tw} {Q Q' : Finset (PlE D.host)} {k k' : ℕ}
    {ψ : D.ntw.RCG i Q →* (D.ntw.Ok i k)ˣ} {ψ' : D.ntw.RCG i' Q' →* (D.ntw.Ok i' k')ˣ} {s s' : Bool} {a : ℤ}
    (h : (⟨i', Q', k', BlochKatoReduction.Gen.psiAt s' ψ'⟩ : TwPack D) = ⟨i, Q, k, (BlochKatoReduction.Gen.psiAt s ψ) ^ a⟩) :
    (⟨i', Q', k', ψ'⟩ : TwPack D) = ⟨i, Q, k, ψ ^ (if s = s' then a else -a)⟩ := by sorry
