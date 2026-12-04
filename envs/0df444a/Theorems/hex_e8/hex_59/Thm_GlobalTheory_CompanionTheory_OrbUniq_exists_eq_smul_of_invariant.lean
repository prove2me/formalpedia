-- Prove2me | Theorems.hex_e8.hex_59.Thm_GlobalTheory_CompanionTheory_OrbUniq_exists_eq_smul_of_invariant
-- name    : GlobalTheory.CompanionTheory.OrbUniq.exists_eq_smul_of_invariant
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:28:00.68694+00:00
-- url     : https://prove2.me/theorems/e8597a66-0f26-5f93-a6e8-2216459bc10e
-- title:
--   Orb Uniq: exists eq smul of invariant
-- statement:
--   The Orb Uniq construction uses the exists eq smul of invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsEqSmulOfInvariant.lean#L17-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsEqSmulOfInvariant.lean#L17-L87

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_3f.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEqSmulOfInvariant
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OrbUniq

theorem GlobalTheory.CompanionTheory.OrbUniq.exists_eq_smul_of_invariant {Γ Y : Type*} [MeasurableSpace Γ] [MeasurableSpace Y]
    (m : Measure Γ) [SFinite m] (hm : m ≠ 0) (lam ν : Measure Y) [SigmaFinite lam] [SigmaFinite ν]
    (hνl : ν ≪ lam) (T : Γ → Y → Y) (hT : Measurable fun p : Γ × Y => T p.1 p.2)
    (hl : ∀ g, lam.map (T g) = lam) (hn : ∀ g, ν.map (T g) = ν)
    (hinv : ∀ g, ∃ g', ∀ y, T g' (T g y) = y ∧ T g (T g' y) = y)
    (O : Set Y) (hO : lam Oᶜ = 0)
    (htr : ∀ y₀ ∈ O, ∀ y ∈ O, ∃ φ : Γ → Γ, Measure.QuasiMeasurePreserving φ m m ∧
      ∀ g, T g y = T (φ g) y₀) :
    ∃ c : ℝ≥0, ν = c • lam := by sorry
