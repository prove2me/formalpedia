-- Prove2me | Theorems.hex_f6.hex_78.Thm_GlobalTheory_T_GLSchemeSubmodule_stable_under_row_perm
-- name    : GlobalTheory.T.GLSchemeSubmodule_stable_under_row_perm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:16:26.082858+00:00
-- url     : https://prove2.me/theorems/f6784e33-6d70-56f3-acd0-359ecdfccbdd
-- title:
--   T: GLScheme Submodule stable under row perm
-- statement:
--   The T construction uses the GLScheme Submodule stable under row perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/GLSchemeSubmoduleStableUnderRowPermStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/GLSchemeSubmoduleStableUnderRowPermStatement.lean#L7-L8

import Mathlib
import Definitions.hex_df.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GLSchemeSubmoduleStableUnderRowPerm
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodTopBot
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_37.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GLSchemeSubmoduleStableUnderRowPermStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions GlobalTheory.Alc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.GLSchemeSubmodule_stable_under_row_perm : ∀ (k : Type) [Field k] (N : ℕ) (lam : DomWeight N) (M : Submodule k (MvPolynomial (Fin N × Fin N) k)), GlobalTheory.Published.IsGLSubmodule k N lam M → ∀ σ : Equiv.Perm (Fin N), ∀ f ∈ M, rename (fun v : Fin N × Fin N => (σ v.1, v.2)) f ∈ M := by sorry
