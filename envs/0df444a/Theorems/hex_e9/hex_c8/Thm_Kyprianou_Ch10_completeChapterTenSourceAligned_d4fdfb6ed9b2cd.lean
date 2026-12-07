-- Prove2me | Theorems.hex_e9.hex_c8.Thm_Kyprianou_Ch10_completeChapterTenSourceAligned_d4fdfb6ed9b2cd
-- name    : Kyprianou.Ch10.completeChapterTenSourceAligned_d4fdfb6ed9b2cd
-- status  : Open
-- author  : @WillR
-- created : 2026-12-07T18:22:19.021854+00:00
-- url     : https://prove2.me/theorems/e9c8aad8-aa54-5ac1-a023-51ac834ae0df
-- title:
--   Kyprianou Chapter 10: all sixteen source-aligned results
-- statement:
--   All sixteen Chapter 10 results, preserving the public milestone order and using the source-faithful corrections.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3
import Definitions.hex_45.hex_b5.Def_Kyprianou_Ch10_ProgenyExitRepairV2
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Calculus.Deriv.Basic
import Definitions.hex_71.hex_e4.Def_Kyprianou_Ch10_Exercise102SolutionV3
import Definitions.hex_02.hex_2f.Def_Kyprianou_Ch10_Exercise103RepairV2
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (extinctionProbability MechanismGrows GreyAtInfinity)
open MeasureTheory Set Filter
open Kyprianou.Ch10.StageD (IsScaleFunction MechanismGrows populationSup)
open MeasureTheory
open scoped ENNReal NNReal
open Kyprianou.Ch10.StageD (MechanismGrows extendedProgenyLaplace)
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10.StageD (MechanismGrows GreyAtInfinity)
open Kyprianou.Ch10.StageDConditioning (populationDensity conditional extinction)
open Kyprianou.Ch10.StageDConditioning (populationDensity sizeBiasedImmigration)
open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology

theorem Kyprianou.Ch10.completeChapterTenSourceAligned_d4fdfb6ed9b2cd :
    (Kyprianou.Ch10.StageD1Certificates.certTheorem10_1) ∧
    (Kyprianou.Ch10.StageD1Certificates.certTheorem10_2) ∧
    (Kyprianou.Ch10.StageD1Certificates.certTheorem10_3) ∧
    (Kyprianou.Ch10.StageD1Certificates.certTheorem10_5) ∧
    (∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters),
      HasPathMarkov Y → HasCadlagPaths Y → HasIdentifiedMechanism Y T →
      T.killing = 0 → MechanismGrows T → GreyAtInfinity T →
      ((∃ x : Time, 0 < x ∧ extinctionProbability Y x < 1) ↔
        SupercriticalMechanism (Mechanism.psi T)) ∧
      (SupercriticalMechanism (Mechanism.psi T) →
        ∀ x : Time, 0 < x → extinctionProbability Y x < 1)) ∧
    (∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ (Y : Kyprianou.Ch10.CSBPRaw Ω) (T : Kyprianou.Ch10.Mechanism.Parameters),
      Kyprianou.Ch10.Bridges.progenyExitIdentitiesV3 Y T) ∧
    (∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters),
      HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
      Kyprianou.Ch10.Bridges.PopulationEndpointsAbsorb Y →
      HasIdentifiedMechanism Y T → T.killing = 0 → MechanismGrows T →
      (∀ (x a : Time), 0 < x → x ≤ a →
        ∀ W : Time → ℝ, Continuous W → IsScaleFunction T 0 W → 0 < W a →
        (Y.law x {ω | populationSup Y ω ≤ (a : Mass)}).toReal = W (a - x) / W a) ∧
      (∀ x : Time, 0 < x →
        Y.law x {ω | populationSup Y ω < ⊤} =
          Immigration.expNegExtended ((Progeny.rightmostRoot (Mechanism.psi T)) * (x : Mass))) ∧
      ((∀ x : Time, 0 < x → Y.law x {ω | populationSup Y ω < ⊤} = 1) ↔
        ¬ SupercriticalMechanism (Mechanism.psi T))) ∧
    (∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters),
      HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
      Kyprianou.Ch10.Bridges.PopulationEndpointsAbsorb Y →
      HasIdentifiedMechanism Y T → T.killing = 0 → MechanismGrows T →
      ∀ (x q : Time), 0 < x →
        (∫⁻ w, extendedProgenyLaplace q (Progeny.total Y.process w) ∂Y.law x) =
          Immigration.expNegExtended ((Progeny.rightInverse (Mechanism.psi T) q) * (x : Mass))) ∧
    (∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ (X : Kyprianou.Ch10.Levy.PositiveJumpPaths Ω)
      (T : Kyprianou.Ch10.Mechanism.Parameters),
      Kyprianou.Ch10.StageDConditioning.theorem10_10_source_typeV2 X T) ∧
    (∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ (X : Kyprianou.Ch10.Levy.PositiveJumpPaths Ω)
      (T : Kyprianou.Ch10.Mechanism.Parameters),
      Kyprianou.Ch10.StageDConditioning.lemma10_11_source_typeV2 X T) ∧
    (∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (ρ : ℝ),
      HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
      HasIdentifiedMechanism Y T → T.killing = 0 →
      HasRightSlope (Mechanism.psi T) (ρ : EReal) → 0 ≤ ρ →
      MechanismGrows T → GreyAtInfinity T →
      ∀ x : Time, 0 < x →
        ∃ (ν : Measure (Time → Mass)) (U : (Time → Mass) → Time → Mass)
          (F : Filtration Time m),
          IsProbabilityMeasure ν ∧ (∀ t : Time, Measurable (fun p => U p t)) ∧
          (∀ t : Time, ν.map (fun p => fun s : Iic t => U p s) =
            ((Y.law x).withDensity (populationDensity Y ρ x t)).map
              (fun w => fun s : Iic t => Y.process s.1 w)) ∧
          (∀ (t : Time) (A : Set Ω), MeasurableSet[naturalPast Y t] A →
            Tendsto (fun s : Time => conditional (Y.law x) A
              {w | (t : Mass)+(s : Mass) < extinction Y w}) atTop
              (nhds (((Y.law x).withDensity (populationDensity Y ρ x t)) A))) ∧
          (∀ᵐ p ∂ν, ∀ t : Time, U p t ≠ 0) ∧
          (∀ t : Time, F t = naturalPast Y t) ∧ OriginalLawMartingaleClause Y F ρ x) ∧
    (∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (ρ : ℝ),
        HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
        HasIdentifiedMechanism Y T → T.killing = 0 →
        HasRightSlope (Mechanism.psi T) (ρ : EReal) → 0 ≤ ρ →
        ∃ (I : Immigration.Parameters) (B : Immigration.CBIRaw (Time → Mass))
          (u : ℝ → Time → ℝ),
          Mechanism.HasCumulantODE u T ∧ B.state = (fun t p => p t) ∧
          I.drift = T.gaussianVariance ∧ I.jumps = T.jumps.withDensity (fun z : Time => (z : Mass)) ∧
          (∀ θ : Time, Immigration.phi I θ = sizeBiasedImmigration T θ) ∧
          (∀ θ : Time, 0 < θ → Immigration.phi I θ =
            ENNReal.ofReal (deriv (fun r => Mechanism.psi T (Real.toNNReal r)) (θ : ℝ) - ρ)) ∧
          Immigration.HasCBILaplace B I (fun t θ => Real.toNNReal (u t θ)) ∧
          ∀ x t : Time, 0 < x →
            (B.original x).map (fun p => fun s : Iic t => p s) =
              ((Y.law x).withDensity (populationDensity Y ρ x t)).map
                (fun w => fun s : Iic t => Y.process s.1 w)) ∧
    (Kyprianou.Ch10.StageD1Certificates.certLemma10_14) ∧
    (Kyprianou.Ch10.StageD1Certificates.certExercise10_1) ∧
    (Kyprianou.Ch10.Exercise102SolutionV3.Exercise102V3) ∧
    (Kyprianou.Ch10.Exercise103Repair.FullExercise) := by
  sorry
