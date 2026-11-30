-- Prove2me | Theorems.hex_ed.hex_ca.Thm_GroundTheory_Automorphic_GL2Classical_one_notMem_levelIdeal
-- name    : GroundTheory.Automorphic.GL2Classical.one_notMem_levelIdeal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:43:52.465127+00:00
-- url     : https://prove2.me/theorems/edcaaa58-1ce9-5b3e-924b-19ca462eb10c
-- title:
--   GL2 Classical: one not Mem level Ideal
-- statement:
--   The GL2 Classical construction uses the one not Mem level Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/HeckeCosets.lean#L56-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/HeckeCosets.lean#L56-L61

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

theorem GroundTheory.Automorphic.GL2Classical.one_notMem_levelIdeal {p : ℕ} (hp : 2 ≤ p) : (1 : 𝔸f) ∉ levelIdeal p := by sorry
