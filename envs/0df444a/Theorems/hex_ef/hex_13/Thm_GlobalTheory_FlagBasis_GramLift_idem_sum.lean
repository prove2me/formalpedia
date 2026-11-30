-- Prove2me | Theorems.hex_ef.hex_13.Thm_GlobalTheory_FlagBasis_GramLift_idem_sum
-- name    : GlobalTheory.FlagBasis.GramLift.idem_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:46:27.182296+00:00
-- url     : https://prove2.me/theorems/ef137581-2eb6-504f-b9c5-494f36efe6a5
-- title:
--   Gram Lift: idem sum
-- statement:
--   The Gram Lift construction uses the idem sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlagBasisLiftGramSignedPermutation.lean#L51-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlagBasisLiftGramSignedPermutation.lean#L51-L57

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_2e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagBasisLiftGramSignedPermutation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV GlobalTheory.FlagBasis
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FlagBasis GlobalTheory.FlagBasis.GramLift
open Formalism.L2.SG.Pf.unitaryCongruence
variable (I : AutInst) (g : ℕ)

theorem GlobalTheory.FlagBasis.GramLift.idem_sum {z0 : VA I} {ew : (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)} (hz : z0 ∈ I.Lf) (hzz : ZMod' I g (hA I z0 z0 + 1))
    (hint : ew ∈ IntAf I.F I.E) (hfull : ∀ y ∈ I.Lf, (1 - ew - sigA I ew) • y ∈ mL I g) :
    ZMod' I g (1 - ew - sigA I ew) := by sorry
