-- Prove2me | Theorems.hex_e2.hex_d8.Thm_GlobalTheory_SmallJumpExample_card_small
-- name    : GlobalTheory.SmallJumpExample.card_small
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:22:47.768247+00:00
-- url     : https://prove2.me/theorems/e2d8fbdd-6477-52d6-b8f3-382f775e2a0a
-- title:
--   Small Jump Example: card small
-- statement:
--   The Small Jump Example construction uses the card small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeckeCharacterExamples/SecondTwistCrystallineSmallOfJumpsOfCrys.lean#L24-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeckeCharacterExamples/SecondTwistCrystallineSmallOfJumpsOfCrys.lean#L24-L37

import Mathlib
import Definitions.hex_79.hex_14.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_BlockSumMultiplicities
import Definitions.hex_fa.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLetterOfLocalEmbedding
import Definitions.hex_ed.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SecondTwistSmallIffExactlyAtAndFinClause
import Definitions.hex_f1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsField
import Definitions.hex_44.hex_f1.Def_Development_AbelianVarietyTheory_Counterexamples_HeckeCharacterExamples_SecondTwistCrystallineSmallOfJumpsOfCrys
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SmallJumpExample
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.FrobeniusOrbits GlobalTheory.HTW GlobalTheory.IndefiniteRowSideFullHecke
open scoped Formalism.Per
variable {R : Ranks} (P : HCParam R) (j : Fin R.m) (s : Bool) (n : ℕ)

theorem GlobalTheory.SmallJumpExample.card_small : ((jT2 P j s).filter fun u : ℤ => |u| ≤ (n : ℤ)).card =
    (Finset.univ.filter fun i : Fin (R.k - 1) => |dj P j s ⌊P.v i⌋| ≤ (n : ℤ)).card +
    (Finset.univ.filter fun i : Fin R.m => |dj P j s (-⌊P.b i⌋)| ≤ (n : ℤ)).card := by sorry
