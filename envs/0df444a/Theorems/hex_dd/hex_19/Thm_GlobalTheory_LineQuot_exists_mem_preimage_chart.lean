-- Prove2me | Theorems.hex_dd.hex_19.Thm_GlobalTheory_LineQuot_exists_mem_preimage_chart
-- name    : GlobalTheory.LineQuot.exists_mem_preimage_chart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:01:26.914402+00:00
-- url     : https://prove2.me/theorems/dd1908c3-63ef-5e64-bf47-b2a0c24dece6
-- title:
--   Line Quot: exists mem preimage chart
-- statement:
--   The Line Quot construction uses the exists mem preimage chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveMapUniqueOfRelation.lean#L44-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveMapUniqueOfRelation.lean#L44-L48

import Mathlib
import Definitions.hex_ed.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmpNaturality
import Definitions.hex_58.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveMapUniqueOfRelation
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.LineQuot
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.LineQuot

theorem GlobalTheory.LineQuot.exists_mem_preimage_chart {k : Type} [CommRing k] {N : ℕ} {T : Scheme.{0}} (χ : T ⟶ PSpace k N)
    (y : T) : ∃ i, y ∈ χ ⁻¹ᵁ ProjSpace.chart k N i := by sorry
