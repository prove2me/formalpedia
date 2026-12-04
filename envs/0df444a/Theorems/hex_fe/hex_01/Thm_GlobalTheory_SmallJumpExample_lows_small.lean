-- Prove2me | Theorems.hex_fe.hex_01.Thm_GlobalTheory_SmallJumpExample_lows_small
-- name    : GlobalTheory.SmallJumpExample.lows_small
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:22:41.588816+00:00
-- url     : https://prove2.me/theorems/fe0165ee-3982-5a68-ac60-fcba45d933a0
-- title:
--   Small Jump Example: lows small
-- statement:
--   The Small Jump Example construction uses the lows small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeckeCharacterExamples/SecondTwistCrystallineSmallOfJumpsOfCrys.lean#L43-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeckeCharacterExamples/SecondTwistCrystallineSmallOfJumpsOfCrys.lean#L43-L58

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
variable {D : D7} (L : SizeData₂ D)

theorem GlobalTheory.SmallJumpExample.lows_small (g : D.R.GG) (j : Fin D.R.m) (s : Bool) (i : Fin D.R.m) :
    |dj (hcAt D g) j s (-⌊(hcAt D g).b i⌋)| ≤ (etaHat L : ℤ) := by sorry
