-- Prove2me | Theorems.hex_eb.hex_86.Thm_GlobalTheory_T_norm_pair_real_points_smul_adelic_vacuum_det_pow
-- name    : GlobalTheory.T.norm_pair_real_points_smul_adelic_vacuum_det_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:08:25.895195+00:00
-- url     : https://prove2.me/theorems/eb86e4cb-b6e4-5a0e-ab55-7a0f2982e6bd
-- title:
--   T: norm pair real points smul adelic vacuum det pow
-- statement:
--   The T construction uses the norm pair real points smul adelic vacuum det pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormPairRealPointsSmulAdelicVacuumDetPowStatement.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormPairRealPointsSmulAdelicVacuumDetPowStatement.lean#L16-L19

import Mathlib
import Definitions.hex_28.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPairRealPointsSmulAdelicVacuumDetPow
import Mathlib
import Definitions.hex_55.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacTheta
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_d8.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPairRealPointsSmulAdelicVacuumDetPowStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
open GlobalTheory.NormSum (Pair Tup minorPol ratG intG Cls gam)
open GlobalTheory.NormDict
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.norm_pair_real_points_smul_adelic_vacuum_det_pow : ∀ {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ t0 : ℂ} {Q : ℕ} (P : Pair D cc δ t0 Q) (X : Data P), IsDict P X →
    (∀ τ, HasInfExp D X.χB τ (-((P.n τ : ℚ) + (P.d : ℚ) / 2))) →
    ∀ g ∈ GinfC X.A, X.om (g, 1) X.vac = (∏ τ, (compAt X.θ τ (Formalism.L2.Theta.mt X.A g)).det ^ P.n τ) • X.vac := by sorry
