-- Prove2me | Theorems.hex_e0.hex_84.Thm_GroundTheory_Automorphic_IsHermitianFor_map
-- name    : GroundTheory.Automorphic.IsHermitianFor.map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T13:11:14.378589+00:00
-- url     : https://prove2.me/theorems/e08437d0-0947-58c9-8500-5aaac3ef812c
-- title:
--   Is Hermitian For: map
-- statement:
--   The Is Hermitian For construction uses the map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianExistenceLocal.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianExistenceLocal.lean#L32-L37

import Mathlib
import Definitions.hex_01.hex_e8.Def_GroundTheory_AutomorphicForms_HermitianHasse
import Definitions.hex_49.hex_8c.Def_GroundTheory_AutomorphicForms_HermitianClassification
import Definitions.hex_a1.hex_a6.Def_GroundTheory_AutomorphicForms_HermitianExistenceLocal
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix
variable {A B : Type*} [CommRing A] [CommRing B] {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [Fintype ι] [DecidableEq ι]

theorem GroundTheory.Automorphic.IsHermitianFor.map {s : A →+* A} {t : B →+* B} (φ : A →+* B) (hφ : ∀ x, φ (s x) = t (φ x))
    {H : Matrix ι ι A} (hH : IsHermitianFor s H) : IsHermitianFor t (H.map φ) := by sorry
