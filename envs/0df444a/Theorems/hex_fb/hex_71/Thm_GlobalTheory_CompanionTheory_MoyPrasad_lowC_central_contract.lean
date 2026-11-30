-- Prove2me | Theorems.hex_fb.hex_71.Thm_GlobalTheory_CompanionTheory_MoyPrasad_lowC_central_contract
-- name    : GlobalTheory.CompanionTheory.MoyPrasad.lowC_central_contract
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:04:39.802253+00:00
-- url     : https://prove2.me/theorems/fb71f82b-1c39-562a-bd2c-37650b842d36
-- title:
--   Moy Prasad: low C central contract
-- statement:
--   The Moy Prasad construction uses the low C central contract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CentralTorusContractsLower.lean#L10-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CentralTorusContractsLower.lean#L10-L61

import Definitions.hex_c9.hex_8a.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MetaplecticLowRank_LowC
import Definitions.hex_2c.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCentralContract
import Definitions.hex_f4.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralTorusContractsLower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MoyPrasad
open PositivityTheory.LowerBoundConstant GlobalTheory GlobalTheory.Published GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead Topology

theorem GlobalTheory.CompanionTheory.MoyPrasad.lowC_central_contract : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n s : ℕ) (d : Fin s → ℕ) (e : (Σ a, Fin (d a)) ≃ Fin n), ∀ U ∈ 𝓝 (1 : GL (Fin n) k),
    ∃ t : Levi k (fun a => Fin (d a)), (∀ m, t * m = m * t) ∧
      ∀ c ∈ lowC k e, (leviEmb k e t)⁻¹ * c * leviEmb k e t ∈ U := by sorry
