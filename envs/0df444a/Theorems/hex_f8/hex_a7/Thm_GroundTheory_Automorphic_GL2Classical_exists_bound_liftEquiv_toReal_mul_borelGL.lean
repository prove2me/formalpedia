-- Prove2me | Theorems.hex_f8.hex_a7.Thm_GroundTheory_Automorphic_GL2Classical_exists_bound_liftEquiv_toReal_mul_borelGL
-- name    : GroundTheory.Automorphic.GL2Classical.exists_bound_liftEquiv_toReal_mul_borelGL
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:55:30.137128+00:00
-- url     : https://prove2.me/theorems/f8a7e1c4-affa-56a6-8f21-a8b7da893a52
-- title:
--   GL2 Classical: exists bound lift Equiv to Real mul borel GL
-- statement:
--   The GL2 Classical construction uses the exists bound lift Equiv to Real mul borel GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ModerateGrowth.lean#L103-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ModerateGrowth.lean#L103-L137

import Mathlib
import Definitions.hex_ef.hex_41.Def_GroundTheory_AutomorphicForms_GL2Classical_GrowthReduction
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Definitions.hex_2f.hex_56.Def_GroundTheory_AutomorphicForms_GL2Classical_ModerateGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Set Filter Topology CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped NumberField.AdeleRing MatrixGroups ModularForm Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm GroundTheory.Global ModularForm
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable {N : ℕ} [NeZero N] {k : ℤ}

theorem GroundTheory.Automorphic.GL2Classical.exists_bound_liftEquiv_toReal_mul_borelGL
    (f : ModularForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k) (τ : GL (Fin 2) ℚ)
    (hτ : 0 < (τ.det.val : ℚ)) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ B : ℝ, ∀ z : ℍ, t₀ ≤ z.im →
      ‖(liftEquiv N k f.toSlashInvariantForm : AdelicGL ℚ 2 → ℂ) (realEmb (toReal τ * borelGL z))‖ ≤
        B * Real.sqrt z.im ^ k := by sorry
