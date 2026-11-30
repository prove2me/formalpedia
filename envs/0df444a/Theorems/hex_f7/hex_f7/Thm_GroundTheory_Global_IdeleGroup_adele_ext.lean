-- Prove2me | Theorems.hex_f7.hex_f7.Thm_GroundTheory_Global_IdeleGroup_adele_ext
-- name    : GroundTheory.Global.IdeleGroup.adele_ext
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:54:18.069674+00:00
-- url     : https://prove2.me/theorems/f7f72ffd-73e0-512c-b2b9-c67bb2c6beda
-- title:
--   Idele Group: adele ext
-- statement:
--   The Idele Group construction uses the adele ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/SIdeleGroups/Places.lean#L108-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/SIdeleGroups/Places.lean#L108-L110

import Mathlib
import Definitions.hex_f2.hex_11.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Galois
import Definitions.hex_74.hex_af.Def_GroundTheory_GlobalFields_IdeleGroups_StandardOpenEquiv
import Definitions.hex_b5.hex_46.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Places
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
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum AdeleBaseChange SemiLocal
open scoped NumberField.AdeleRing RestrictedProduct
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
open GroundTheory.Global.IdeleGroup
variable (v : HeightOneSpectrum (𝓞 K))

theorem GroundTheory.Global.IdeleGroup.adele_ext {a b : 𝔸[L]} (h₁ : a.1 = b.1) (h₂ : ∀ w : HeightOneSpectrum (𝓞 L), a.2 w = b.2 w) :
    a = b := by sorry
