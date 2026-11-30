-- Prove2me | Theorems.hex_eb.hex_9c.Thm_GroundTheory_Automorphic_GL2Classical_mem_Gamma0Level_of
-- name    : GroundTheory.Automorphic.GL2Classical.mem_Gamma0Level_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:43:49.838383+00:00
-- url     : https://prove2.me/theorems/eb9cb566-7e99-5e22-9e0b-2c9c8f231861
-- title:
--   GL2 Classical: mem Gamma0 Level of
-- statement:
--   The GL2 Classical construction uses the mem Gamma0 Level of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/HeckeCosets.lean#L107-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/HeckeCosets.lean#L107-L119

import Mathlib
import Definitions.hex_1b.hex_13.Def_GroundTheory_AutomorphicForms_GL2Classical_Adelic
import Definitions.hex_c1.hex_d4.Def_GroundTheory_AutomorphicForms_GL2Classical_ConstantTerm
import Definitions.hex_44.hex_9d.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open GroundTheory.Global
open scoped Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable (N : ℕ) [NeZero N]

theorem GroundTheory.Automorphic.GL2Classical.mem_Gamma0Level_of {g : FiniteAdelicGL ℚ 2}
    (hg : ∀ a b, (g : Matrix (Fin 2) (Fin 2) 𝔸f) a b ∈ integralFiniteAdeles (𝓞 ℚ) ℚ)
    (hdet : ((Matrix.GeneralLinearGroup.det g)⁻¹ : 𝔸fˣ).val ∈ integralFiniteAdeles (𝓞 ℚ) ℚ)
    (hc : (g : Matrix (Fin 2) (Fin 2) 𝔸f) 1 0 ∈ levelIdeal N) : g ∈ Gamma0Level N := by sorry
