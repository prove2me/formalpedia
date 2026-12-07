-- Prove2me | Theorems.hex_e0.hex_56.Thm_GlobalTheory_CompanionTheory_IrredMod_exists_decomp
-- name    : GlobalTheory.CompanionTheory.IrredMod.exists_decomp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:05:21.624475+00:00
-- url     : https://prove2.me/theorems/e0565526-53fc-5d2a-a388-0afe0436f0e6
-- title:
--   Irred Mod: exists decomp
-- statement:
--   The Irred Mod construction uses the exists decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IrreducibleCuspidalFormL2Mem.lean#L39-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IrreducibleCuspidalFormL2Mem.lean#L39-L81

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_36.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalKTypeFiniteStatement
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_17.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleCuspidalFormL2Mem
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_41.hex_87.Thm_GlobalTheory_InfAdeleCM_exists_decomp
import Theorems.hex_8c.hex_41.Thm_GlobalTheory_RealPar_KStabLie_exists_decomp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IrredMod
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {K : Type*} [Group K]

theorem GlobalTheory.CompanionTheory.IrredMod.exists_decomp {W : Type*} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ K W)
    (π : K →* (X →L[ℂ] X)) (hn : ∀ g v, ‖π g v‖ = ‖v‖) (P : X → Prop) (Y : Submodule ℂ X) [FiniteDimensional ℂ Y]
    (hY : ∀ g, ∀ v ∈ Y, π g v ∈ Y) (hP : ∀ v ∈ Y, P v) {v : X} (hv : v ∈ Y) :
    ∃ x ∈ Y ⊓ (⨆ (T : W →ₗ[ℂ] X) (_ : (∀ k w, T (ρ k w) = π k (T w)) ∧ ∀ w, P (T w)), LinearMap.range T),
      v - x ∈ (⨆ (T : W →ₗ[ℂ] X) (_ : (∀ k w, T (ρ k w) = π k (T w)) ∧ ∀ w, P (T w)), LinearMap.range T)ᗮ := by sorry
