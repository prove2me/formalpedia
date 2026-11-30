-- Prove2me | Theorems.hex_ef.hex_5e.Thm_DiscreteGroups_sglob_LConv_repr_delta
-- name    : DiscreteGroups.sglob.LConv.repr_delta
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:41:44.87513+00:00
-- url     : https://prove2.me/theorems/ef5e98eb-36e4-5c97-b30a-a6d80536496c
-- title:
--   LConv: repr delta
-- statement:
--   The LConv construction uses the repr delta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvSepR.lean#L29-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvSepR.lean#L29-L43

import Mathlib
import Definitions.hex_de.hex_3d.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSepW
import Definitions.hex_96.hex_47.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSepR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.LocLanglands GlobalTheory.Whittaker Topology
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
  {ψ : AddChar k Circle} (hψ : Continuous ψ) {I : (GL (Fin m) k → ℂ) →ₗ[ℂ] ℂ}
  {B : WT (m := m) ψ →ₗ⋆[ℂ] WT (m := m) ψ →ₗ[ℂ] ℂ}
include hψ

theorem DiscreteGroups.sglob.LConv.repr_delta (hI : PosInt I) (hB : IsInvForm (rhoW ψ) B) {K : Subgroup (GL (Fin m) k)} (hK : Good ψ K)
    {y : WT (m := m) ψ} (hy : ∀ κ ∈ K, rhoW ψ κ y = y) :
    I (fun g => (delta ψ K : GL (Fin m) k → ℂ) g * Wf ψ hψ I B y g) = B y (delta ψ K) := by sorry
