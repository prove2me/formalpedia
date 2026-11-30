-- Prove2me | Theorems.hex_ea.hex_1c.Thm_GlobalTheory_VolHeckeCompare_compare
-- name    : GlobalTheory.VolHeckeCompare.compare
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:09:52.152289+00:00
-- url     : https://prove2.me/theorems/ea1c81e2-4c5c-5cbb-881c-e5576299279a
-- title:
--   Vol Hecke Compare: compare
-- statement:
--   The Vol Hecke Compare construction uses the compare property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsFundamentalDomainOfHaar.lean#L624-L648
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsFundamentalDomainOfHaar.lean#L624-L648

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_0d.hex_2f.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_UnitaryVolumePairs
import Definitions.hex_42.hex_25.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroupStatement
import Definitions.hex_26.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqIsMulRightInvariantStatement
import Definitions.hex_e6.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsHyperbolicCompletionStatement
import Definitions.hex_8e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FinrankAddTwoMulOfHyperbolicPairsStatement
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticExtNormFormOverAlgebraStatement
import Definitions.hex_61.hex_35.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticFormIdeleValuesMemNhdsOneStatement
import Definitions.hex_02.hex_51.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIdeleNotMulNormStatement
import Definitions.hex_e1.hex_bb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsInfEmbUnique
import Definitions.hex_0f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsFundamentalDomainOfHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.VolHeckeCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.VolHeckeCompare.compare (D : D7) :
    (AE D = UnitaryVolumePairs.AE D ∧ infPart D = UnitaryVolumePairs.infPart D ∧ finPart D = UnitaryVolumePairs.finPart D ∧ idF D = UnitaryVolumePairs.resF D ∧
      intAE D = UnitaryVolumePairs.intAfE D) ∧
    (∀ χ : (AE D)ˣ →* Circle, (IsHeckeChar D χ ↔ χ ∈ UnitaryVolumePairs.HeckeChar D) ∧
      (∀ τ a, HasInfExp D χ τ a ↔ UnitaryVolumePairs.HasExponent χ τ a) ∧
      (UnramEverywhere D χ ↔ UnitaryVolumePairs.IsUnramified χ) ∧
      ∀ n, ResEta D χ n ↔ UnitaryVolumePairs.RestrictsToEtaPow χ n) ∧
    (∀ η : (AF D.host.F)ˣ →* Circle, (IsEta D η ↔ UnitaryVolumePairs.normGroup D ≤ η.ker ∧ η ≠ 1) ∧
      ((IsEta D η ∧ ∀ η', IsEta D η' → η' = η) ↔ ∀ a, (η a : ℂ) = UnitaryVolumePairs.eta D a) ∧
      ((UnitaryVolumePairs.normGroup D).index = 2 → (IsEta D η ↔ ∀ a, (η a : ℂ) = UnitaryVolumePairs.eta D a))) ∧
    (∀ (V : HSp D) (i : ℕ) (C : Matrix (Fin V.rank) (Fin i) D.host.E), IsIsoSub V C ↔
      LinearIndependent D.host.E (colVec V C) ∧ ∀ a b, V.hD (colVec V C a) (colVec V C b) = 0) ∧
    (∀ (V V' : HSp D) (i : ℕ), IsWittLower V V' i ↔ UnitaryVolumePairs.IsMinusHyp V i V') ∧
    (∀ (V : HSp D) (P Q : ℕ) (μ : Measure (GA D V)),
      (P + Q = V.rank ∧ IsVolMeasG D V (fun _ => P) (fun _ => Q) μ ↔ UnitaryVolumePairs.IsVolMeasure V P Q μ) ∧
      (UnitaryVolumePairs.IsOfKind V P Q → ∀ 𝓕, IsVolPair D V μ 𝓕 ↔ UnitaryVolumePairs.IsVolPair V P Q μ 𝓕)) ∧
    ((∀ W : HSp D, W.SigOK → (∃ s, ∀ τ, W.sig τ = s) → VolTieAt D W) ↔ UnitaryVolumePairs.VolumeTie D) ∧
    (VolTieG D ↔
      UnitaryVolumePairs.VolumeTie D ∧ ∀ W : HSp D, W.SigOK → (¬ ∃ s, ∀ τ, W.sig τ = s) → VolTieAt D W) := by sorry
