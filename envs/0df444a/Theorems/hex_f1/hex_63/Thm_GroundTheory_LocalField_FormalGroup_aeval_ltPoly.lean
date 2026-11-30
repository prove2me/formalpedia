-- Prove2me | Theorems.hex_f1.hex_63.Thm_GroundTheory_LocalField_FormalGroup_aeval_ltPoly
-- name    : GroundTheory.LocalField.FormalGroup.aeval_ltPoly
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:34:23.087185+00:00
-- url     : https://prove2.me/theorems/f16368c2-2768-47f4-80b0-87c3094faf2d
-- title:
--   Formal Group: aeval lt Poly
-- statement:
--   The Formal Group construction uses the aeval lt Poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTorsion.lean#L123-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTorsion.lean#L123-L128

import Mathlib
import Definitions.hex_f6.hex_70.Def_GroundTheory_LocalFields_LubinTatePoints
import Definitions.hex_50.hex_55.Def_GroundTheory_LocalFields_Eisenstein
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Polynomial
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {L : Type*} [Field L] [ValuativeRel L] [Algebra K L] [ValuativeExtension K L]
variable {π : 𝒪[K]}
omit [ValuativeRel L] [ValuativeExtension K L]

theorem GroundTheory.LocalField.FormalGroup.aeval_ltPoly (z : L) :
    aeval z ((ltPoly π).map (algebraMap 𝒪[K] K)) =
      algebraMap K L (π : K) * z + z ^ Nat.card 𝓀[K] := by sorry
