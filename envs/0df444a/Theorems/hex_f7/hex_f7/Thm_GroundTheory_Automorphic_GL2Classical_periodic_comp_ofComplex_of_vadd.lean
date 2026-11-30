-- Prove2me | Theorems.hex_f7.hex_f7.Thm_GroundTheory_Automorphic_GL2Classical_periodic_comp_ofComplex_of_vadd
-- name    : GroundTheory.Automorphic.GL2Classical.periodic_comp_ofComplex_of_vadd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:42:51.00027+00:00
-- url     : https://prove2.me/theorems/f7f7ceaa-ac40-59ac-b609-5c678612592d
-- title:
--   GL2 Classical: periodic comp of Complex of vadd
-- statement:
--   The GL2 Classical construction uses the periodic comp of Complex of vadd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/CuspConverse.lean#L26-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/CuspConverse.lean#L26-L38

import Mathlib
import Definitions.hex_f5.hex_e4.Def_GroundTheory_AutomorphicForms_GL2Classical_Cuspidal
import Definitions.hex_93.hex_58.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspConverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Set Filter Topology CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped NumberField.AdeleRing MatrixGroups ModularForm Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm GroundTheory.Global ModularForm
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ

theorem GroundTheory.Automorphic.GL2Classical.periodic_comp_ofComplex_of_vadd {F : ℍ → ℂ} {M : ℝ} (hper : ∀ z : ℍ, F (M +ᵥ z) = F z) :
    Function.Periodic (F ∘ ofComplex) M := by sorry
