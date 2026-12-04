-- Prove2me | Theorems.hex_ea.hex_cf.Thm_GlobalTheory_PMon_Twist_potentiallySemistable_of_lubinTateTwist
-- name    : GlobalTheory.PMon.Twist.potentiallySemistable_of_lubinTateTwist
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:48:37.449069+00:00
-- url     : https://prove2.me/theorems/eacf5e45-2308-5d91-abf5-e0e6707862d3
-- title:
--   Twist: potentially Semistable of lubin Tate Twist
-- statement:
--   The Twist construction uses the potentially Semistable of lubin Tate Twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LubinTateTwistTotalWeightZeroProof.lean#L44-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LubinTateTwistTotalWeightZeroProof.lean#L44-L76

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_98.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLubinTateCharacterUnramifiedPeriodStatement
import Definitions.hex_d5.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ScalGLCommute
import Definitions.hex_bb.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasHodgeTateWeightFrameCharacterTwistStatement
import Definitions.hex_a5.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateTwistTotalWeightZeroProof
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Twist
variable {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.PMon.Twist.potentiallySemistable_of_lubinTateTwist (P : LocPrime l) {K K' : FinExt l} (hK : K.1 ≤ K'.1) (ρ : ↥(GK K) →* GL n ↥(MaximalUnramifiedExtension l))
    (χ : ↥(GK K') →* (↥(MaximalUnramifiedExtension l))ˣ) (x : P.R.Bˣ) (a : ℤ)
    (hact : ∀ g : ↥(GK K'), P.actQ (g : GQ l) (x : P.R.B) = algebraMap ↥(MaximalUnramifiedExtension l) P.R.B (χ g : ↥(MaximalUnramifiedExtension l)) * x) :
    AdmSt P (twist hK ρ χ a) → AdmSt P ρ := by sorry
