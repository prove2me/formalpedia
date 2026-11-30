-- Prove2me | Theorems.hex_ea.hex_0d.Thm_GlobalTheory_FlagBasis_GramLift_flagVec_gram
-- name    : GlobalTheory.FlagBasis.GramLift.flagVec_gram
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:16:39.102226+00:00
-- url     : https://prove2.me/theorems/ea0df19e-120b-5044-8357-96ab28c7a798
-- title:
--   Gram Lift: flag Vec gram
-- statement:
--   The Gram Lift construction uses the flag Vec gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlagBasisLiftGramSignedPermutation.lean#L143-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlagBasisLiftGramSignedPermutation.lean#L143-L176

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
variable {I : AutInst} {g : ℕ} {ρ k : ℕ} {e0 f0 : Fin ρ → VA I} {z0 : VA I} {bw bwd : Fin k → VA I} {ew : (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)}

theorem GlobalTheory.FlagBasis.GramLift.flagVec_gram (hR : IsRefFrame I g e0 f0 z0 bw bwd ew) {n : ℕ} (hn : n = 2 * ρ + k + 1) (i j : Fin n) :
    ZMod' I g (hA I (flagVec e0 f0 z0 bw bwd i.val) (flagVec e0 f0 z0 bw bwd j.val) - flagGram (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F) n ρ k i j) := by sorry
