-- Prove2me | Theorems.hex_f4.hex_aa.Thm_GlobalTheory_FlagBasis_sigInt_coe
-- name    : GlobalTheory.FlagBasis.sigInt_coe
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:19:15.120766+00:00
-- url     : https://prove2.me/theorems/f4aad875-ce25-508c-9811-0524bef3de88
-- title:
--   Flag Basis: sig Int coe
-- statement:
--   The Flag Basis construction uses the sig Int coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlagLevelCharacterEqPsiDivN.lean#L69-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlagLevelCharacterEqPsiDivN.lean#L69-L70

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
open GlobalTheory GlobalTheory.FlagBasis

theorem GlobalTheory.FlagBasis.sigInt_coe (I : AutInst) (s : Formalism.L2.Herm.intAf I.F I.E) :
    ((sigInt I s : Formalism.L2.Herm.intAf I.F I.E) : I.E ⊗[I.F] Af I.F) = sigA I s := by sorry
