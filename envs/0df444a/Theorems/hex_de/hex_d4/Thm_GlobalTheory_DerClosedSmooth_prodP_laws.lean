-- Prove2me | Theorems.hex_de.hex_d4.Thm_GlobalTheory_DerClosedSmooth_prodP_laws
-- name    : GlobalTheory.DerClosedSmooth.prodP_laws
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:30:47.746822+00:00
-- url     : https://prove2.me/theorems/ded48114-ce7a-5bce-8d12-2000d14d9d5e
-- title:
--   Der Closed Smooth: prod P laws
-- statement:
--   The Der Closed Smooth construction uses the prod P laws property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DerivativeAlongLieAlgebraPreservesSmoothSpace.lean#L98-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DerivativeAlongLieAlgebraPreservesSmoothSpace.lean#L98-L121

import Mathlib
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_13.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfInnerSmooth
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_63.hex_20.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RWordRTrAdelic
import Definitions.hex_a9.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasFDerivAtOfContinuousPartialsStatement
import Definitions.hex_46.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ISmulOneMemUnitaryLie
import Definitions.hex_66.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerivativeAlongLieAlgebraPreservesSmoothSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DerClosedSmooth
open GlobalTheory.Mem.RealTranslate GlobalTheory.PointAtPlaceHom GlobalTheory.Mem.Lift
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D}

theorem GlobalTheory.DerClosedSmooth.prodP_laws (hθ : IsInfFam θ) {k : ℕ} (τs : Fin k → D.what₂.Tau)
    (Xs : Fin k → Matrix (Fin V.rank) (Fin V.rank) ℂ) (hX : ∀ i, Xs i ∈ lieAt V (τs i)) :
    SmFam θ (prodP θ τs Xs) ∧ Continuous (prodP θ τs Xs) ∧ ∀ i, ∃ B : (Fin k → ℝ) → GA D V, SmFam θ B ∧ ∀ t s,
      prodP θ τs Xs (Function.update t i (t i + s)) =
        prodP θ τs Xs t * oneP θ V (τs i) (adAt θ (B t) (τs i) (Xs i)) s := by sorry
