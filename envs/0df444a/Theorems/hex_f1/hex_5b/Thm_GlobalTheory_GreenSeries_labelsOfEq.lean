-- Prove2me | Theorems.hex_f1.hex_5b.Thm_GlobalTheory_GreenSeries_labelsOfEq
-- name    : GlobalTheory.GreenSeries.labelsOfEq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:02:02.158853+00:00
-- url     : https://prove2.me/theorems/f15b1087-ad6b-5b21-b594-07822ff7531f
-- title:
--   Green Series: labels Of Eq
-- statement:
--   The Green Series construction uses the labels Of Eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdFactorsOfMonic.lean#L189-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdFactorsOfMonic.lean#L189-L221

import Mathlib
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_GreenSeriesSt
import Definitions.hex_19.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaOfPow
import Definitions.hex_f5.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterDecompositionAndClassFunctionExpansion
import Definitions.hex_a0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraProductListIsCharacterAndPermInvari
import Definitions.hex_70.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraProductListDegree
import Definitions.hex_66.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterPairingHarishChandraCuspidalMackey
import Definitions.hex_c6.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerDimensionHarishChandraInductionMul
import Definitions.hex_0f.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerDimensionCuspidalGreenDegreeEqOne
import Definitions.hex_56.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdFactorsOfMonic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.GLq
open scoped Classical
open GlobalTheory GlobalTheory.GreenSeries

theorem GlobalTheory.GreenSeries.labelsOfEq : ∀ (g : ℕ) [Fact g.Prime] (Q Q' : List ((ZMod g)[X] × Pc g)) (n : ℕ),
    (∀ p ∈ Q ++ Q', IsCusp p.2.2) → (∀ p ∈ Q ++ Q', ∀ q ∈ Q ++ Q', p.2 = q.2 → p.1 = q.1) →
    (Q.map Prod.fst).Nodup → degL (Q.map Prod.snd) = n → degL (Q'.map Prod.snd) = n →
    hcL (Q.map Prod.snd) n = hcL (Q'.map Prod.snd) n →
    (↑(Q.map Prod.fst) : Multiset (ZMod g)[X]) = ↑(Q'.map Prod.fst) := by sorry
