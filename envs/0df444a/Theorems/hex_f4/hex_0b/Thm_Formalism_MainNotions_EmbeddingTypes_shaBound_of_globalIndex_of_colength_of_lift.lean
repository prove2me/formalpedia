-- Prove2me | Theorems.hex_f4.hex_0b.Thm_Formalism_MainNotions_EmbeddingTypes_shaBound_of_globalIndex_of_colength_of_lift
-- name    : Formalism.MainNotions.EmbeddingTypes.shaBound_of_globalIndex_of_colength_of_lift
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T20:25:12.736022+00:00
-- url     : https://prove2.me/theorems/f40b0bd2-fee6-4e91-84a1-abd562de91f0
-- title:
--   Embedding Types: sha Bound of global Index of colength of lift
-- statement:
--   The Embedding Types construction uses the sha Bound of global Index of colength of lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L995-L1003
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L995-L1003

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
open Formalism.MainNotions.TruncatedSeriesCountingIdentities (Decl CoefExt locC)
variable {D : D7}
variable (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i) (dc : Decl D i)
variable {ep : Bool}

theorem Formalism.MainNotions.EmbeddingTypes.shaBound_of_globalIndex_of_colength_of_lift (e' : ℕ) (c0 : HeightOneSpectrum (𝓞 D.host.E) → ℕ) (cB : ℕ) (hL : hypL i)
    (hD : hypDecl i dc ep) (hπ : π ∈ D.nd.Z i)
    (hN5 : LargeLevelLemmas.GlobalIndexTheoremPlaces i r ρ π dc (lenRowSplit i dc e' c0) (fun _ => e') cB)
    (hTB : TruncatedSeriesCountingIdentities.admTB i r π cB) (hJ : JumpConditions i ρ π dc) (hRow : ColengthRowPlaceBound i r ρ π dc e' c0)
    (hLift : LiftExponentColumn i r dc e') : ShaBoundTheoremB i ρ π dc e' c0 cB := by sorry
