-- Prove2me | Theorems.hex_f7.hex_db.Thm_GlobalTheory_UnitInvBilin_rot_conj_cc
-- name    : GlobalTheory.UnitInvBilin.rot_conj_cc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:08:20.917983+00:00
-- url     : https://prove2.me/theorems/f7dba183-db4c-508a-ab5d-d32f55450080
-- title:
--   Unit Inv Bilin: rot conj cc
-- statement:
--   The Unit Inv Bilin construction uses the rot conj cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantBilinearTraceFormula.lean#L74-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantBilinearTraceFormula.lean#L74-L89

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_c1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityHermitianMetrics
import Definitions.hex_3c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobiDensityWeightedThetaIntegralZero
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Definitions.hex_dc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeWeightedRootProductSum
import Definitions.hex_69.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantBilinearTraceFormula
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory Matrix
open GlobalTheory GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.VdmRec GlobalTheory.ArchLim
open GlobalTheory.MixDens (emb jacDens)
open GlobalTheory.FlagFibre (Low uni)
open GlobalTheory.FlagFormDeg (apolar)
open ReciprocityTheory.L2DbarEstimates (V cHess bas)
open scoped ContDiff ComplexOrder Classical
open GlobalTheory GlobalTheory.UnitInvBilin
open Matrix

theorem GlobalTheory.UnitInvBilin.rot_conj_cc {r : ℕ} (a c : Fin r) (hac : a ≠ c) (x y : ℝ) :
    (rot a c x y)ᴴ * single c c 1 * rot a c x y =
      ((y : ℂ) ^ 2) • single a a (1 : ℂ) + (-((x : ℂ) * y)) • single a c 1 + (-((x : ℂ) * y)) • single c a 1 +
        ((x : ℂ) ^ 2) • single c c 1 := by sorry
