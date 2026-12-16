-- Prove2me | Theorems.hex_e5.hex_68.Thm_GlobalTheory_LagrangianAverage_exists_lift_basis
-- name    : GlobalTheory.LagrangianAverage.exists_lift_basis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:37:54.223484+00:00
-- url     : https://prove2.me/theorems/e5685b70-3f0a-5e4f-98d5-30d017cb2d71
-- title:
--   Lagrangian Average: exists lift basis
-- statement:
--   The Lagrangian Average construction uses the exists lift basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagrangianSpanFinrank.lean#L37-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagrangianSpanFinrank.lean#L37-L56

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_70.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AveragedIntegralFunctional
import Definitions.hex_e7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicStoneVonNeumannLagrangianUniquenessStatement
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_4d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerLatticeSumIntegrableStatement
import Definitions.hex_43.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerLatticeDistributionContinuousStatement
import Definitions.hex_3a.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerThetaLatticeTranslationStatement
import Definitions.hex_b7.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerLatticeIntegralNonvanishingStatement
import Definitions.hex_9d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianLatticeThetaIntegralFormula
import Definitions.hex_28.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianLatticeThetaIntegralBoundStatement
import Definitions.hex_91.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianSpanFinrank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.LagrangianAverage

theorem GlobalTheory.LagrangianAverage.exists_lift_basis : ∀ (F : Type) [Field F] (κ : Type) [Fintype κ] (Λ : Submodule F ((κ → F) × (κ → F))),
    ∃ (r : ℕ) (u : Fin r → (κ → F) × (κ → F)),
    (∀ j, u j ∈ Λ) ∧ LinearIndependent F (fun j => (u j).1) ∧ ∀ v ∈ Λ, ∃ c : Fin r → F, v.1 = ∑ j, c j • (u j).1 := by sorry
