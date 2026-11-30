-- Prove2me | Theorems.hex_fe.hex_9c.Thm_P2M_GlobalTheory_LcImage_LcZ_aeval_polyR__9daa4ac69db0
-- name    : P2M_GlobalTheory_LcImage_LcZ_aeval_polyR__9daa4ac69db0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:04:19.863046+00:00
-- url     : https://prove2.me/theorems/fe9c3a48-4c69-5e85-bd63-0aa2cb05056f
-- title:
--   P2 M Global Theory Lc Image Lc Z aeval poly R  9daa4ac69db0: P2 M Global Theory Lc Image Lc Z aeval poly R  9daa4ac69db0
-- statement:
--   The P2 M Global Theory Lc Image Lc Z aeval poly R  9daa4ac69db0 construction uses the P2 M Global Theory Lc Image Lc Z aeval poly R  9daa4ac69db0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinDescentMonodromyImageValuation.lean#L134-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinDescentMonodromyImageValuation.lean#L134-L138

import Mathlib
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImagePolynomialAction
import Definitions.hex_3f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroSmulMemMapOfAevalMulEqZero
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameDescentConnectionSemisimpleEigenvaluesStatement
import Definitions.hex_e6.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinDescentOperatorPreservesLatticeStatement
import Definitions.hex_0c.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinDescentMonodromyImageValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.LcImage
open GlobalTheory.IndefiniteRowSideFullHecke.ImagePolynomialAction
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a]
  {η H : ℕ} (D : BKDat O K l e a ι η H)

theorem P2M_GlobalTheory_LcImage_LcZ_aeval_polyR__9daa4ac69db0 (U : Finset ℤ) (w : D.Zl) :
    D.LcZ (Polynomial.aeval D.LcZ (polyR₁ l e U η) w) =
      Polynomial.aeval D.LcZ (polyR l e U η) w - (((polyR l e U η).eval 0 : ℤ) : K) • w := by sorry

alias «GlobalTheory».«LcImage».«LcZ_aeval_polyR₁» := P2M_GlobalTheory_LcImage_LcZ_aeval_polyR__9daa4ac69db0
