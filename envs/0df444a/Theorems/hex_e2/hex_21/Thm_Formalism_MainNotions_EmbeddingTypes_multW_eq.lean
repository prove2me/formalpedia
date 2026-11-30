-- Prove2me | Theorems.hex_e2.hex_21.Thm_Formalism_MainNotions_EmbeddingTypes_multW_eq
-- name    : Formalism.MainNotions.EmbeddingTypes.multW_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T21:25:18.801636+00:00
-- url     : https://prove2.me/theorems/e221af0a-16a6-5e9a-81ae-9b21af99cd1e
-- title:
--   Embedding Types: mult W eq
-- statement:
--   The Embedding Types construction uses the mult W eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L915-L924
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L915-L924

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

theorem Formalism.MainNotions.EmbeddingTypes.multW_eq (hπ : π ∈ D.nd.Z i) (hg0 : D.nd.l i ≠ D.host.g 0) (hg1 : D.nd.l i ≠ D.host.g 1)
    (hBl : ambBlock i r ρ π) (w : HeightOneSpectrum (𝓞 D.host.E))
    (hw : w ∈ placesOver D.host.E (D.nd.l i)) (C : CoefExt D i w hw)
    (τ : Br.Kw D.nbr i w hw →ₐ[ℚ_[D.nd.l i]] ↥C.LL.1) (sgn : ℤ) (Cl Lo : Finset ℤ)
    (hs : ShapeJumps D.R.k D.R.m D.R.t sgn Cl Lo
      (multV (Br.PD D.loc D.nbr i w hw) (matRep (locC C (rTwO D.nd i r π))) τ)) (a : ℤ) :
    multV (Br.PD D.loc D.nbr i w hw) (matRep (locC C (WpO D.nd i ρ π))) τ a =
      if a ∈ Cl ∪ Lo then 1 else 0 := by sorry
