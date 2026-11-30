-- Prove2me | Theorems.hex_f8.hex_88.Thm_GlobalTheory_AlgCharFromGal_charpoly_fin_one
-- name    : GlobalTheory.AlgCharFromGal.charpoly_fin_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:13:47.793975+00:00
-- url     : https://prove2.me/theorems/f888d20b-0f09-56cd-b5a5-d4c64e7a3dee
-- title:
--   Alg Char From Gal: charpoly fin one
-- statement:
--   The Alg Char From Gal construction uses the charpoly fin one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AlgebraicCharacterOfAdm.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AlgebraicCharacterOfAdm.lean#L12-L14

import Mathlib
import Definitions.hex_e2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JumpDictCrysAtOfWeights
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_19.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GaloisAdmissibleIffRepPureAvatar
import Definitions.hex_aa.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraicCharacterOfAdm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.AlgCharFromGal

theorem GlobalTheory.AlgCharFromGal.charpoly_fin_one {K : Type*} [CommRing K] (M : Matrix (Fin 1) (Fin 1) K) :
    M.charpoly = X - C (M 0 0) := by sorry
