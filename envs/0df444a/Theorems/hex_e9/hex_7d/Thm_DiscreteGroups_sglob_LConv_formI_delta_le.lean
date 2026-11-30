-- Prove2me | Theorems.hex_e9.hex_7d.Thm_DiscreteGroups_sglob_LConv_formI_delta_le
-- name    : DiscreteGroups.sglob.LConv.formI_delta_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:54:10.163341+00:00
-- url     : https://prove2.me/theorems/e97d0d17-4691-541d-b375-cf8b856c00e5
-- title:
--   LConv: form I delta le
-- statement:
--   The LConv construction uses the form I delta le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvSepB.lean#L64-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvSepB.lean#L64-L71

import Mathlib
import Definitions.hex_42.hex_ec.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSepA
import Definitions.hex_5a.hex_b8.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSepB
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

theorem DiscreteGroups.sglob.LConv.formI_delta_le (I : (GL (Fin m) k → ℂ) →ₗ[ℂ] ℂ) {K K' : Subgroup (GL (Fin m) k)} (hK : Good ψ K)
    (hK' : Good ψ K') (hle : K' ≤ K) : formI ψ I (delta ψ K) (delta ψ K') = cK ψ I K' := by sorry
