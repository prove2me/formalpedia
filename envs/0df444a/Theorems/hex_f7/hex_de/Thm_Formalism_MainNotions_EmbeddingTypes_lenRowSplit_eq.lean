-- Prove2me | Theorems.hex_f7.hex_de.Thm_Formalism_MainNotions_EmbeddingTypes_lenRowSplit_eq
-- name    : Formalism.MainNotions.EmbeddingTypes.lenRowSplit_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T21:29:04.213044+00:00
-- url     : https://prove2.me/theorems/f7de8834-d55d-5c20-940a-4b221deba276
-- title:
--   Embedding Types: len Row Split eq
-- statement:
--   The Embedding Types construction uses the len Row Split eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L676-L680
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L676-L680

import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Module Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.EmbeddingTypes
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Classical
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i) (dc : Formalism.MainNotions.TruncatedSeriesCountingIdentities.Decl D i)

theorem Formalism.MainNotions.EmbeddingTypes.lenRowSplit_eq (e' : ℕ) (c0 : HeightOneSpectrum (𝓞 D.host.E) → ℕ)
    {u v : HeightOneSpectrum (𝓞 D.host.E)} (hu : u ∈ dc.col) (huv : IsConjPl D.host u v) :
    lenRowSplit i dc e' c0 v = rowNum e' c0 u := by sorry
