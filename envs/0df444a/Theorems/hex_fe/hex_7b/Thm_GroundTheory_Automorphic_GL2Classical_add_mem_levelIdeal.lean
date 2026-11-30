-- Prove2me | Theorems.hex_fe.hex_7b.Thm_GroundTheory_Automorphic_GL2Classical_add_mem_levelIdeal
-- name    : GroundTheory.Automorphic.GL2Classical.add_mem_levelIdeal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:43:40.801215+00:00
-- url     : https://prove2.me/theorems/fe7b1fc5-b720-537c-b496-dc7977a0ff88
-- title:
--   GL2 Classical: add mem level Ideal
-- statement:
--   The GL2 Classical construction uses the add mem level Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/HeckeCosets.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/HeckeCosets.lean#L26-L28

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

theorem GroundTheory.Automorphic.GL2Classical.add_mem_levelIdeal {N : ℕ} {x y : 𝔸f} (hx : x ∈ levelIdeal N) (hy : y ∈ levelIdeal N) :
    x + y ∈ levelIdeal N := by sorry
