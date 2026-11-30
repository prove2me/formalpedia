-- Prove2me | Theorems.hex_f9.hex_96.Thm_GlobalTheory_T_embTypeUe_iff_localEmbeddingInCMHalfType
-- name    : GlobalTheory.T.embTypeUe_iff_localEmbeddingInCMHalfType
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:23:41.827213+00:00
-- url     : https://prove2.me/theorems/f996f43c-dbb2-570b-9008-bf96bc666df5
-- title:
--   T: emb Type Ue iff local Embedding In CMHalf Type
-- statement:
--   The T construction uses the emb Type Ue iff local Embedding In CMHalf Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EmbTypeUeIffLocalEmbeddingInCMHalfTypeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EmbTypeUeIffLocalEmbeddingInCMHalfTypeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_68.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EmbTypeUeIffLocalEmbeddingInCMHalfType
import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_f2.hex_c2.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SplitPlaceTypes
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EmbTypeUeIffLocalEmbeddingInCMHalfTypeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.embTypeUe_iff_localEmbeddingInCMHalfType : ∀ (D : D7) (i : D.nd.Loc) (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i)) (ep : Bool) (τ : Br.Kw D.nbr i w hw →ₐ[ℚ_[D.nd.l i]] Br.LL D.nbr i w hw), EmbeddingTypes.EmbTypeUe (i := i) (w := w) (hw := hw) ep τ ↔ GlobalTheory.IndefiniteRowSideFullHecke.SplitPlaceTypes.EmbIn (N := D.nd) D.nbr i ep w hw τ := by sorry
