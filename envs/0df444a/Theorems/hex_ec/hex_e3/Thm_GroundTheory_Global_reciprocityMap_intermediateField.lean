-- Prove2me | Theorems.hex_ec.hex_e3.Thm_GroundTheory_Global_reciprocityMap_intermediateField
-- name    : GroundTheory.Global.reciprocityMap_intermediateField
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:23:27.359561+00:00
-- url     : https://prove2.me/theorems/ece3bb2b-c05e-50b4-936d-5cd9339e82b9
-- title:
--   Global: reciprocity Map intermediate Field
-- statement:
--   The Global construction uses the reciprocity Map intermediate Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ExistenceTheorem/Kummer.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ExistenceTheorem/Kummer.lean#L20-L23

import Mathlib
import Definitions.hex_02.hex_cc.Def_GroundTheory_GlobalFields_ExistenceTheorem_KummerNorm
import Definitions.hex_a4.hex_3d.Def_GroundTheory_GlobalFields_ClassFieldConsequences_OpenSubgroup
import Definitions.hex_53.hex_b2.Def_GroundTheory_GlobalFields_ExistenceTheorem_Kummer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IdeleGroup IntermediateField
  GroundTheory.ProfCoh
open scoped NumberField.AdeleRing
noncomputable section
universe u
variable {K : Type*} [Field K] [NumberField K] {M : Type*} [Field M] [NumberField M] [Algebra K M]
  [IsAbelianGalois K M]

theorem GroundTheory.Global.reciprocityMap_intermediateField (L : IntermediateField K M) (c : IdeleClassGroup K) :
    reciprocityMap K L c = (reciprocityMap K M c).restrictNormal L := by sorry
