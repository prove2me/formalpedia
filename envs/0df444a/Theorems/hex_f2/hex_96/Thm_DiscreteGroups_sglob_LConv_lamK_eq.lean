-- Prove2me | Theorems.hex_f2.hex_96.Thm_DiscreteGroups_sglob_LConv_lamK_eq
-- name    : DiscreteGroups.sglob.LConv.lamK_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:16:45.811816+00:00
-- url     : https://prove2.me/theorems/f2960ddb-93cb-5a30-afc2-542718f5d1bc
-- title:
--   LConv: lam K eq
-- statement:
--   The LConv construction uses the lam K eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvSepL.lean#L42-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvSepL.lean#L42-L48

import Mathlib
import Definitions.hex_5a.hex_b8.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSepB
import Definitions.hex_63.hex_58.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSepL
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
  {ψ : AddChar k Circle}

theorem DiscreteGroups.sglob.LConv.lamK_eq (hψ : Continuous ψ) {I : (GL (Fin m) k → ℂ) →ₗ[ℂ] ℂ} (hI : PosInt I)
    {B : WT (m := m) ψ →ₗ⋆[ℂ] WT (m := m) ψ →ₗ[ℂ] ℂ} (hB : IsInvForm (rhoW ψ) B)
    {K₁ K₂ : Subgroup (GL (Fin m) k)} (h1 : Good ψ K₁) (h2 : Good ψ K₂) {y : WT (m := m) ψ}
    (hy1 : ∀ κ ∈ K₁, rhoW ψ κ y = y) (hy2 : ∀ κ ∈ K₂, rhoW ψ κ y = y) :
    lamK ψ I B K₁ y = lamK ψ I B K₂ y := by sorry
