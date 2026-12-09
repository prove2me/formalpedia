-- Prove2me | Theorems.hex_e5.hex_cd.Thm_GlobalTheory_Unf_FlatForm_enorm_flatFun_le
-- name    : GlobalTheory.Unf.FlatForm.enorm_flatFun_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T07:14:21.735344+00:00
-- url     : https://prove2.me/theorems/e5cdb845-72b3-5ab1-a0e2-9d795fe9c171
-- title:
--   Flat Form: enorm flat Fun le
-- statement:
--   The Flat Form construction uses the enorm flat Fun le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlatMapIntegrableAndBoundedLinearForm.lean#L41-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlatMapIntegrableAndBoundedLinearForm.lean#L41-L48

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_ac.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedCoordinateThetaFunLeSchwartzMajorantLevelStatement
import Definitions.hex_3b.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegrableSchwartzMajorantPullbackUnitriangularStatement
import Definitions.hex_0b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergOperatorThetaFunctionalMixedSourceModeStatement
import Definitions.hex_19.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergSupSobolevSeminormThetaLawsStatement
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_5d.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapIntegrableAndBoundedLinearForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open scoped ComplexOrder ENNReal NNReal ContDiff
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.FlatForm
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
variable {V V₀ W W₀ : HSp D} {ρ σ : ℕ} (dV : HypDec V V₀ ρ) (dW : HypDec W W₀ σ)
  {μS : Measure (Mx D W.rank ρ)} {𝓕S : Set (Mx D W.rank ρ)} {μT : Measure (Mx D σ V₀.rank)} {𝓕T : Set (Mx D σ V₀.rank)}

theorem GlobalTheory.Unf.FlatForm.enorm_flatFun_le (hψ : IsStdChar D ψ (-1)) (hT : μT 𝓕T = 1) (f : WO V W → ℂ) (x : Mx D W.rank ρ)
    (M : Mx D W.rank ρ → ℝ≥0∞) (hM : ∀ x' w', ‖dV.mixS W ψ μS 𝓕S f x' w'‖ₑ ≤ M x') (y : Mx D V₀.rank σ)
    (w : WO V₀ W₀) (u : UX D ρ) :
    ‖flatFun ψ dV dW μS 𝓕S μT 𝓕T x y f w u‖ₑ ≤ M (x ⬝ u.1.1) := by sorry
