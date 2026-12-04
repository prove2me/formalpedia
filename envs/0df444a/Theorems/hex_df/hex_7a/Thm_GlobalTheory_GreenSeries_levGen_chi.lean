-- Prove2me | Theorems.hex_df.hex_7a.Thm_GlobalTheory_GreenSeries_levGen_chi
-- name    : GlobalTheory.GreenSeries.levGen_chi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:01:58.040113+00:00
-- url     : https://prove2.me/theorems/df7a6cd6-57d8-5c11-b150-a030f7415b0d
-- title:
--   Green Series: lev Gen chi
-- statement:
--   The Green Series construction uses the lev Gen chi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdFactorsOfMonic.lean#L43-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdFactorsOfMonic.lean#L43-L54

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
open GlobalTheory.BadShare GlobalTheory.BadShare.Basic
variable {g : ℕ} [Fact g.Prime] {N : ℕ}

theorem GlobalTheory.GreenSeries.levGen_chi (ψ : AddChar (ZMod g) ℂ) (hψ : ψ ≠ 1) (hN : 0 < N) (x : GG g N) :
    (levGen ψ hψ hN).chi x =
      ψ (∑ i ∈ Finset.range (N - 1), Formalism.MainNotions.ArithmeticCylinders.entN (x : Matrix (Fin N) (Fin N) (ZMod g)) i (i + 1)) := by sorry
