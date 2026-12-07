-- Prove2me | Theorems.hex_f2.hex_72.Thm_GlobalTheory_Mem_LiftFin_word_ker
-- name    : GlobalTheory.Mem.LiftFin.word_ker
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:46:44.084411+00:00
-- url     : https://prove2.me/theorems/f2724e44-eaea-53b4-b32b-cb177ca8735e
-- title:
--   Lift Fin: word ker
-- statement:
--   The Lift Fin construction uses the word ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/KernelLiftGelfandInvariantFiniteOfFinite.lean#L20-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/KernelLiftGelfandInvariantFiniteOfFinite.lean#L20-L31

import Mathlib
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_bf.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaKernelLiftConvergesContinuousGrowthDerivStatement
import Definitions.hex_9b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GelfandOperatorAdjointDecayingStatement
import Definitions.hex_29.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmoothFunctionsOfClosedRightDerivativesStatement
import Definitions.hex_a5.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelLiftGelfandInvariantFiniteOfFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum GlobalTheory.Mem.AutSpace GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.CuspDecay GlobalTheory.Mem.Lift
open scoped TensorProduct ContDiff Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiftFin
variable {D : D7} {θ : InfF D} {V W : HSp D} {M : Type} [AddCommGroup M] [Module ℂ M]
  {κ : M →ₗ[ℂ] (GA D V → GA D W → ℂ)}

theorem GlobalTheory.Mem.LiftFin.word_ker (hκ : IsKerSys θ V W κ) (l : List (D.what₂.Tau × Matrix (Fin V.rank) (Fin V.rank) ℂ))
    (hl : ∀ p ∈ l, p.2 ∈ lieAt V p.1) (f : M) : ∃ f', ∀ h, word θ V l (fun g => κ f g h) = fun g => κ f' g h := by sorry
