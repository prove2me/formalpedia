-- Prove2me | Theorems.hex_f9.hex_f9.Thm_DiscreteGroups_sglob_LConv_mem_span_delta_of_cover
-- name    : DiscreteGroups.sglob.LConv.mem_span_delta_of_cover
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:18:11.798265+00:00
-- url     : https://prove2.me/theorems/f9f96af8-55fc-5a38-b1f4-68ef8c91c97f
-- title:
--   LConv: mem span delta of cover
-- statement:
--   The LConv construction uses the mem span delta of cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvSepM.lean#L285-L352
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvSepM.lean#L285-L352

import Mathlib
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_eb.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSepM
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_40.hex_72.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_congruenceSubgroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.LocLanglands GlobalTheory.Whittaker Topology
open GroundTheory.Automorphic.GLnLocal (congruenceSubgroup isOpen_congruenceSubgroup isCompact_congruenceSubgroup)
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
variable (ψ : AddChar k Circle)
variable {ψ}

theorem DiscreteGroups.sglob.LConv.mem_span_delta_of_cover {K : Subgroup (GL (Fin m) k)} (hKo : IsOpen (K : Set (GL (Fin m) k)))
    (hKc : IsCompact (K : Set (GL (Fin m) k))) (D : Set (GL (Fin m) k)) (s : Finset (GL (Fin m) k)) :
    (∀ g ∈ s, g ∈ D) → ∀ x : WT (m := m) ψ, (∀ κ ∈ K, rhoW ψ κ x = x) →
      (∀ y, (x : GL (Fin m) k → ℂ) y ≠ 0 → ∃ g ∈ s, ∃ u ∈ unipB k (Fin m), ∃ κ ∈ K, y = u * g * κ) →
      x ∈ Submodule.span ℂ {y | ∃ g ∈ D, Good ψ (K.map (MulAut.conj g).toMonoidHom) ∧
        y = rhoW ψ g⁻¹ (delta ψ (K.map (MulAut.conj g).toMonoidHom))} := by sorry
