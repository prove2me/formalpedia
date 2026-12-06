-- Prove2me | Theorems.hex_e2.hex_6e.Thm_GlobalTheory_SpanIsot_irr_le_isotIn
-- name    : GlobalTheory.SpanIsot.irr_le_isotIn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:58:26.304648+00:00
-- url     : https://prove2.me/theorems/e26e3580-a048-57c3-b26f-5f9f7eb1eb9d
-- title:
--   Span Isot: irr le isot In
-- statement:
--   The Span Isot construction uses the irr le isot In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SmoothAdmissibleUnitaryMemSupIsotypicParts.lean#L164-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SmoothAdmissibleUnitaryMemSupIsotypicParts.lean#L164-L271

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_3c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFiniteClass
import Definitions.hex_96.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothAdmissibleUnitaryMemSupIsotypicParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.SpanIsot
open Formalism.L2.NG Formalism.AUTREP Formalism.IndefR.principalLevelFrame

theorem GlobalTheory.SpanIsot.irr_le_isotIn {D : D7} {n : ℕ} {A : Type} [AddCommGroup A] [Module ℂ A]
    (ρ : GAf D.host.E n →* Module.End ℂ A) (C : Submodule ℂ A)
    (h7 : ∀ x ∈ C, ∃ N : ℕ, 0 < N ∧ ∀ κ, Cong D.host.E n N κ → ρ κ x = x)
    (W : Submodule ℂ A) (hWC : W ≤ C) (hW0 : W ≠ ⊥) (hWs : ∀ h, ∀ x ∈ W, ρ h x ∈ W)
    (hWi : ∀ W' ≤ W, (∀ h, ∀ x ∈ W', ρ h x ∈ W') → W' = ⊥ ∨ W' = W) :
    ∃ π : FinTyp D.host.E n, W ≤ isotIn (D := D) ρ C π := by sorry
