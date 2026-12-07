-- Prove2me | Theorems.hex_f7.hex_7a.Thm_GroundTheory_Global_localComponent_heckeCharacterOfChar
-- name    : GroundTheory.Global.localComponent_heckeCharacterOfChar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:48:36.601487+00:00
-- url     : https://prove2.me/theorems/f77a97cf-ad64-5216-845f-a292018ad733
-- title:
--   Global: local Component hecke Character Of Char
-- statement:
--   The Global construction uses the local Component hecke Character Of Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/OneDim.lean#L83-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/OneDim.lean#L83-L90

import Mathlib
import Definitions.hex_5d.hex_d6.Def_GroundTheory_GlobalFields_GlobalReciprocity_General
import Definitions.hex_02.hex_6d.Def_GroundTheory_GlobalFields_GlobalReciprocity_Frobenius
import Definitions.hex_3a.hex_2f.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassFieldLocal
import Definitions.hex_51.hex_6c.Def_GroundTheory_GlobalFields_ClassFieldConsequences_ConductorLocal
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_fb.hex_69.Def_GroundTheory_GlobalFields_Artin_InflationTower
import Definitions.hex_8b.hex_23.Def_GroundTheory_GlobalFields_Artin_OneDim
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
open IsDedekindDomain NumberField IntermediateField WithZero
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (χ : Gal(L/K) →* ℂˣ)

theorem GroundTheory.Global.localComponent_heckeCharacterOfChar (v : HeightOneSpectrum (𝓞 K))
    (a : (v.adicCompletion K)ˣ) :
    (heckeCharacterOfChar χ).localComponent v a =
      toCircleHom (charBar χ) (localSymbol (charField χ) v a) := by sorry
