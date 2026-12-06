-- Prove2me | Theorems.hex_ff.hex_d0.Thm_GlobalTheory_Mem_GelfParts_exists_adj
-- name    : GlobalTheory.Mem.GelfParts.exists_adj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T23:23:27.338478+00:00
-- url     : https://prove2.me/theorems/ffd0129a-7de5-575a-955b-328f4d8be41c
-- title:
--   Gelf Parts: exists adj
-- statement:
--   The Gelf Parts construction uses the exists adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GelfandOperatorAdjointDecaying.lean#L113-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GelfandOperatorAdjointDecaying.lean#L113-L131

import Mathlib
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_76.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegrationByPartsRightDerivativeAdelicQuotientStatement
import Definitions.hex_96.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GelfandOperatorAdjointDecaying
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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.GelfParts
open GlobalTheory.SmoothForms MulOpposite
variable {M : Type} [AddCommGroup M] [Module ℂ M] (P Q : Submodule ℂ M) (B : M → M → ℂ)
  (h1 : ∀ x ∈ P, ∀ x' ∈ P, ∀ y ∈ Q, B (x + x') y = B x y + B x' y)
  (h2 : ∀ x ∈ P, ∀ y ∈ Q, ∀ y' ∈ Q, B x (y + y') = B x y + B x y')
include h1 h2

theorem GlobalTheory.Mem.GelfParts.exists_adj {n : ℕ} {E : Fin n → Fin n → Module.End ℂ M} (hE : Formalism.REAL.GlRel E)
    (hP : ∀ a b, ∀ x ∈ P, E a b x ∈ P) (hQ : ∀ a b, ∀ y ∈ Q, E a b y ∈ Q)
    (h : ∀ a b, ∀ x ∈ P, ∀ y ∈ Q, B (E a b x) y = B x (-E a b y)) (k : ℕ) :
    ∃ z ∈ Algebra.adjoin ℂ (Set.range (gelfA E)), (∀ y ∈ Q, z y ∈ Q) ∧
      ∀ x ∈ P, ∀ y ∈ Q, B (gelfA E k x) y = B x (z y) := by sorry
