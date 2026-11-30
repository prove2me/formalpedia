-- Prove2me | Theorems.hex_f8.hex_5d.Thm_DiscreteGroups_sglob_LConv_repr
-- name    : DiscreteGroups.sglob.LConv.repr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:43:02.430762+00:00
-- url     : https://prove2.me/theorems/f85de3e4-71c1-538e-ac07-30f131bb857a
-- title:
--   LConv: repr
-- statement:
--   The LConv construction uses the repr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvSepR.lean#L47-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvSepR.lean#L47-L67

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

theorem DiscreteGroups.sglob.LConv.repr (hI : PosInt I) (hB : IsInvForm (rhoW ψ) B) (y x : WT (m := m) ψ) :
    I (fun g => (x : GL (Fin m) k → ℂ) g * Wf ψ hψ I B y g) = B y x := by sorry
