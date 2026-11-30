-- Prove2me | Theorems.hex_ec.hex_97.Thm_GlobalTheory_Proof_ConjugatePlaces_isConjPl_unique
-- name    : GlobalTheory.Proof.ConjugatePlaces.isConjPl_unique
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:19:10.621157+00:00
-- url     : https://prove2.me/theorems/ec9750a8-38c5-5f6b-8e29-ef6aa87fec4a
-- title:
--   Conjugate Places: is Conj Pl unique
-- statement:
--   The Conjugate Places construction uses the is Conj Pl unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConjugatePlaces.lean#L37-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConjugatePlaces.lean#L37-L42

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_f2.hex_c2.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SplitPlaceTypes
import Definitions.hex_e4.hex_65.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SplitPlacesEmbeddingType
import Definitions.hex_0d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NotDvdDiscrHost
import Definitions.hex_a4.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjugatePlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.ConjugatePlaces
open GlobalTheory.IndefiniteRowSideFullHecke
variable {R : Ranks} (H : Host R)
variable {H}

theorem GlobalTheory.Proof.ConjugatePlaces.isConjPl_unique {w w₁ w₂ : HeightOneSpectrum (𝓞 H.E)} (h₁ : IsConjPl H w w₁)
    (h₂ : IsConjPl H w w₂) : w₁ = w₂ := by sorry
