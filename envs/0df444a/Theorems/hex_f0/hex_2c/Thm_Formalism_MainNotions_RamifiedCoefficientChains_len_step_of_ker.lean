-- Prove2me | Theorems.hex_f0.hex_2c.Thm_Formalism_MainNotions_RamifiedCoefficientChains_len_step_of_ker
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.len_step_of_ker
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:36:54.421979+00:00
-- url     : https://prove2.me/theorems/f02c2ee7-2fbb-5ced-bcc5-32d7f7e4270e
-- title:
--   Ramified Coefficient Chains: len step of ker
-- statement:
--   The Ramified Coefficient Chains construction uses the len step of ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LatticeFiniteCohomologyGeneratorBound.lean#L82-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LatticeFiniteCohomologyGeneratorBound.lean#L82-L92

import Mathlib
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Definitions.hex_61.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalTheoryWindows
import Definitions.hex_86.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeFiniteCohomologyGeneratorBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {O : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]
  {Q : Type} [AddCommGroup Q] [Module O Q]
variable {M : Type} [AddCommGroup M] [Module O M]

theorem Formalism.MainNotions.RamifiedCoefficientChains.len_step_of_ker (A B P : Submodule O M) (ob : ↥B →ₗ[O] Q)
    (hker : ∀ x : ↥B, ob x = 0 → (x : M) ∈ A) :
    Module.length O (↥B ⧸ (A ⊔ P).comap B.subtype) ≤ Module.length O Q := by sorry
