-- Prove2me | Theorems.hex_e4.hex_81.Thm_GroundTheory_Global_restrictAb_artinMap_finiteEmbedding
-- name    : GroundTheory.Global.restrictAb_artinMap_finiteEmbedding
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:43:30.586686+00:00
-- url     : https://prove2.me/theorems/e481de45-3afc-5540-8ab6-a86c9705a898
-- title:
--   Global: restrict Ab artin Map finite Embedding
-- statement:
--   The Global construction uses the restrict Ab artin Map finite Embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalArtinMap/ArtinMap.lean#L133-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalArtinMap/ArtinMap.lean#L133-L137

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
variable {K : Type*} [Field K] [NumberField K] {Ω : Type*} [Field Ω] [Algebra K Ω] [IsGalois K Ω]
  (L : IntermediateField K Ω) [FiniteDimensional K L] [IsAbelianGalois K L]

theorem GroundTheory.Global.restrictAb_artinMap_finiteEmbedding (v : HeightOneSpectrum (𝓞 K))
    (a : (v.adicCompletion K)ˣ) :
    restrictAb L (le_maximalAbelianExtension L)
        (artinMap K Ω (IdeleClassGroup.mk K (finiteEmbedding v a))) = localSymbol L v a := by sorry
