-- Prove2me | Theorems.hex_fa.hex_46.Thm_Formalism_MainNotions_N_Ln34_frobpin_geom
-- name    : Formalism.MainNotions.N.Ln34.frobpin_geom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:54:29.05277+00:00
-- url     : https://prove2.me/theorems/fa464d34-ef63-476f-9f46-34d58c109b20
-- title:
--   Ln34: frobpin geom
-- statement:
--   The Ln34 construction uses the frobpin geom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FrobPiNPf.lean#L33-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FrobPiNPf.lean#L33-L89

import Definitions.hex_4e.hex_75.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantUniformizer
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_37.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrobPiNPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]

theorem Formalism.MainNotions.N.Ln34.frobpin_geom (I : Ideal A) [IsAdicComplete I M] (f : M →+ M)
    (hf : ∀ k : ℕ, ∀ y ∈ (I ^ k • ⊤ : Submodule A M), f y ∈ (I ^ (k + 1) • ⊤ : Submodule A M))
    (b : M) : ∃! y : M, f y - y = b := by sorry
