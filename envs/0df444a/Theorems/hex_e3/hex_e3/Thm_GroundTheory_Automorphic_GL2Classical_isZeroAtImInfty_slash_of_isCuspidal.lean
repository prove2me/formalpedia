-- Prove2me | Theorems.hex_e3.hex_e3.Thm_GroundTheory_Automorphic_GL2Classical_isZeroAtImInfty_slash_of_isCuspidal
-- name    : GroundTheory.Automorphic.GL2Classical.isZeroAtImInfty_slash_of_isCuspidal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:42:55.967284+00:00
-- url     : https://prove2.me/theorems/e3e36ea3-d673-5c3b-8b92-17425ebdb022
-- title:
--   GL2 Classical: is Zero At Im Infty slash of is Cuspidal
-- statement:
--   The GL2 Classical construction uses the is Zero At Im Infty slash of is Cuspidal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/CuspConverse.lean#L165-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/CuspConverse.lean#L165-L174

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
variable {N : ℕ} [NeZero N] {k : ℤ}

theorem GroundTheory.Automorphic.GL2Classical.isZeroAtImInfty_slash_of_isCuspidal (f : ModularForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)
    (hcusp : IsCuspidal (liftEquiv N k f.toSlashInvariantForm : AdelicGL ℚ 2 → ℂ)) (δ : GL (Fin 2) ℚ)
    (hδ : 0 < (δ.det.val : ℚ)) : IsZeroAtImInfty ((f : ℍ → ℂ) ∣[k] toReal δ) := by sorry
