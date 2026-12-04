-- Prove2me | Theorems.hex_f9.hex_f8.Thm_GlobalTheory_FockVecInj_pureTensorO_injective
-- name    : GlobalTheory.FockVecInj.pureTensorO_injective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T13:45:39.58565+00:00
-- url     : https://prove2.me/theorems/f9f859d6-2706-5178-becc-a4f6fbbe9ca5
-- title:
--   Fock Vec Inj: pure Tensor O injective
-- statement:
--   The Fock Vec Inj construction uses the pure Tensor O injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PureTensorOInjective.lean#L174-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PureTensorOInjective.lean#L174-L270

import Mathlib
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkAd
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_57.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRealPlaceSymplecticFormPositiveComplexStru
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_32.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsHeisenbergDerivativeLinearOperators
import Definitions.hex_8f.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeisenbergDerivativeCommutatorRelation
import Definitions.hex_44.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureTensorOInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FockVecInj
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis
variable {D : D7}

theorem GlobalTheory.FockVecInj.pureTensorO_injective : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (V W : HSp D), IsStdChar D ψ (-1) → IsInfFam θ → ∀ (sV BV : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) (s BW : D.what₂.Tau → Matrix (Fin W.rank) (Fin W.rank) ℂ) (pV pW : D.what₂.Tau → ℕ), (∀ τ, IsCartanInv (gramAt D V τ) (sV τ)) → (∀ τ, IsCartanInv (gramAt D W τ) (s τ)) → (∀ τ, IsONBasis (gramAt D V τ) (sV τ) (BV τ) (pV τ)) → (∀ τ, IsONBasis (gramAt D W τ) (s τ) (BW τ) (pW τ)) → V.SigOK → W.SigOK → ∀ f, IsThetaFunO ψ V W f → (∀ τ, IsFockVacAt (heisO ψ V W) θ τ (cplxO (sV τ) (s τ)) f) → f ≠ 0 → Function.Injective (pureTensorO ψ θ V W sV s BV BW f) := by sorry
