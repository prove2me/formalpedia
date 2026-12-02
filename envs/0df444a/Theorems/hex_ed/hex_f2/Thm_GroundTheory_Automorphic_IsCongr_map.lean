-- Prove2me | Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
-- name    : GroundTheory.Automorphic.IsCongr.map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T12:57:21.182152+00:00
-- url     : https://prove2.me/theorems/edf2c400-94d3-58f1-9e93-013604cb8b17
-- title:
--   Is Congr: map
-- statement:
--   The Is Congr construction uses the map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianLocalForms.lean#L165-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianLocalForms.lean#L165-L171

import Mathlib
import Definitions.hex_ce.hex_b4.Def_GroundTheory_AutomorphicForms_HermitianBinaryValues
import Definitions.hex_30.hex_4a.Def_GroundTheory_AutomorphicForms_UnitaryGroupScheme
import Definitions.hex_bf.hex_10.Def_GroundTheory_AutomorphicForms_HermitianLocalForms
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
open Module Matrix TensorProduct
variable {A : Type*} [CommRing A] (s : A →+* A) {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {s}

theorem GroundTheory.Automorphic.IsCongr.map {B : Type*} [CommRing B] {t : B →+* B} (φ : A →+* B)
    (hφ : ∀ x, φ (s x) = t (φ x)) {H H' : Matrix ι ι A} (h : IsCongr s H H') :
    IsCongr t (H.map φ) (H'.map φ) := by sorry
