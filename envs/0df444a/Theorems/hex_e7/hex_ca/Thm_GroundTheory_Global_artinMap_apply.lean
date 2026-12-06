-- Prove2me | Theorems.hex_e7.hex_ca.Thm_GroundTheory_Global_artinMap_apply
-- name    : GroundTheory.Global.artinMap_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:43:43.767928+00:00
-- url     : https://prove2.me/theorems/e7ca4d86-fd56-50af-8627-54d8225757ff
-- title:
--   Global: artin Map apply
-- statement:
--   The Global construction uses the artin Map apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalArtinMap/ArtinMap.lean#L115-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalArtinMap/ArtinMap.lean#L115-L119

import Mathlib
import Definitions.hex_43.hex_9c.Def_GroundTheory_GlobalFields_ExistenceTheorem_ExistsIsAbelianGaloisRangeIdeleClassNormEqOfFini
import Definitions.hex_b4.hex_af.Def_GroundTheory_GlobalFields_NormResidueSymbol_RestrictNormalInfiniteLocalSymbol
import Definitions.hex_68.hex_35.Def_GroundTheory_GlobalFields_NormResidueSymbol_FunctorialLocal
import Definitions.hex_56.hex_2b.Def_GroundTheory_LocalFields_MaximalAbelianExtension
import Definitions.hex_9b.hex_88.Def_GroundTheory_GlobalFields_GlobalArtinMap_ArtinMap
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
open IsDedekindDomain NumberField IntermediateField IdeleGroup GroundTheory.LocalField SemiLocal
noncomputable section
universe u
variable (K : Type*) [Field K] [NumberField K] (Ω : Type*) [Field Ω] [Algebra K Ω] [IsGalois K Ω]
variable {K Ω}

theorem GroundTheory.Global.artinMap_apply (L : IntermediateField K Ω) [FiniteDimensional K L] [IsAbelianGalois K L]
    (c : IdeleClassGroup K) (l : L) :
    ((artinMap K Ω c ⟨l, le_maximalAbelianExtension L l.2⟩ : maximalAbelianExtension K Ω) : Ω) =
      ((reciprocityMap K L c l : L) : Ω) := by sorry
