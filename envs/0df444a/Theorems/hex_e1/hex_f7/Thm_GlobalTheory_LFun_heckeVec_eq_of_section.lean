-- Prove2me | Theorems.hex_e1.hex_f7.Thm_GlobalTheory_LFun_heckeVec_eq_of_section
-- name    : GlobalTheory.LFun.heckeVec_eq_of_section
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T09:58:11.954443+00:00
-- url     : https://prove2.me/theorems/e1f764a3-94d2-451e-a5fd-f66f4cb878a6
-- title:
--   LFun: hecke Vec eq of section
-- statement:
--   The LFun construction uses the hecke Vec eq of section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsSatVecUOfIsSphericalU.lean#L26-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsSatVecUOfIsSphericalU.lean#L26-L33

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_e7.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineOppositeParabolicUnitaryLeviSectionEq
import Definitions.hex_40.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormEulerPolySubOneLe
import Definitions.hex_82.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinsumDosetIndSmul
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open NumberField IsDedekindDomain Formalism.UG GlobalTheory.PRep
variable {G H V W : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable {ρ : Representation ℂ G V} {K : Subgroup G} {h : G → ℂ} {x : V}

theorem GlobalTheory.LFun.heckeVec_eq_of_section (hh : IsBiInv K h) (hx : x ∈ fixed ρ K) (s : G ⧸ K → G)
    (hs : ∀ c, (s c : G ⧸ K) = c) : heckeVec ρ K h x = ∑ᶠ c, h (s c) • ρ (s c) x := by sorry
