-- Prove2me | Theorems.hex_f9.hex_2f.Thm_GlobalTheory_FrobPowDefect_defect_frob
-- name    : GlobalTheory.FrobPowDefect.defect_frob
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:53:55.957187+00:00
-- url     : https://prove2.me/theorems/f92fecfc-bd47-5915-8616-5fec474a1ce9
-- title:
--   Frob Pow Defect: defect frob
-- statement:
--   The Frob Pow Defect construction uses the defect frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiLogarithmLevelOneDefectFrobeniusPow.lean#L115-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiLogarithmLevelOneDefectFrobeniusPow.lean#L115-L146

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_77.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBaseChangeFiniteProjectiveReflexive
import Definitions.hex_4b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousEvaluationExistsUniqueSubstNatura
import Definitions.hex_bb.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstSubIn
import Definitions.hex_cc.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NmulSucc
import Definitions.hex_19.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedInOfQuasiLogarithmStatement
import Definitions.hex_9b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupFormalChartEvNatMultipleEqConvPowerStatement
import Definitions.hex_db.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmLevelOneDefectFrobeniusPow
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_49.hex_75.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_expand

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrobPowDefect
variable {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q]

theorem GlobalTheory.FrobPowDefect.defect_frob (p : ℕ) (hp : p ≠ 0) (t : B →+* B) (s : Q →+* Q)
    (hs : ∀ b, s (algebraMap B Q b) = algebraMap B Q (t b)) {d : ℕ}
    (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B) (h0 : ∀ i, constantCoeff (nmul μ p i) = 0)
    (f : MvPowerSeries (Fin d) Q) :
    defect μ p (frob p s f) = expand p hp (map s (defect μ p f)) +
      (subst (up Q fun i => expand p hp (map t (nmul μ p i))) (map s f) -
        subst (up Q fun i => nmul μ p i ^ p) (map s f)) := by sorry
