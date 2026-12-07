-- Prove2me | Theorems.hex_ea.hex_cc.Thm_GroundTheory_Global_artinLocalLog_character
-- name    : GroundTheory.Global.artinLocalLog_character
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:51:21.222714+00:00
-- url     : https://prove2.me/theorems/eacc1343-e6a1-5825-bd07-c90f50754c1f
-- title:
--   Global: artin Local Log character
-- statement:
--   The Global construction uses the artin Local Log character property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/OneDimL.lean#L47-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/OneDimL.lean#L47-L67

import Mathlib
import Definitions.hex_8b.hex_23.Def_GroundTheory_GlobalFields_Artin_OneDim
import Definitions.hex_4e.hex_9b.Def_GroundTheory_GlobalFields_Artin_SeriesEuler
import Definitions.hex_d9.hex_7b.Def_GroundTheory_GlobalFields_Artin_OneDimL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (χ : Gal(L/K) →* ℂˣ)
open Classical

theorem GroundTheory.Global.artinLocalLog_character (v : HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    artinLocalLog K L (fun g ↦ (χ g : ℂ)) s v =
      if ∀ σ ∈ (placeAbove (L := L) v).asIdeal.inertia Gal(L/K), χ σ = 1 then
        -Complex.log (1 - χ (arithFrobAt (𝓞 K) Gal(L/K) (placeAbove (L := L) v).asIdeal) *
          (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))
      else 0 := by sorry
