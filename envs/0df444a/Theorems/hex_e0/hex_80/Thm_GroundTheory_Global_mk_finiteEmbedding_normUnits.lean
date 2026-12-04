-- Prove2me | Theorems.hex_e0.hex_80.Thm_GroundTheory_Global_mk_finiteEmbedding_normUnits
-- name    : GroundTheory.Global.mk_finiteEmbedding_normUnits
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:22:04.608808+00:00
-- url     : https://prove2.me/theorems/e0806f74-fdb9-51da-9177-90e18f020070
-- title:
--   Global: mk finite Embedding norm Units
-- statement:
--   The Global construction uses the mk finite Embedding norm Units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/LocalSurjective.lean#L44-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/LocalSurjective.lean#L44-L52

import Mathlib
import Definitions.hex_99.hex_21.Def_GroundTheory_GlobalFields_NormResidueSymbol_FunctorialFinite
import Definitions.hex_8b.hex_f5.Def_GroundTheory_GlobalFields_GlobalReciprocity_LocalSurjective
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
open IsDedekindDomain NumberField SemiLocal AdeleBaseChange IdeleGroup
open scoped Pointwise
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {L : Type*} [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)] (v : HeightOneSpectrum (𝓞 K))
omit [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)]

theorem GroundTheory.Global.mk_finiteEmbedding_normUnits (w : PlacesOver L v) (z : (w.1.adicCompletion L)ˣ) :
    IdeleClassGroup.mk K (finiteEmbedding v
        (LocalField.normUnits (v.adicCompletion K) (w.1.adicCompletion L) z)) =
      ideleClassNorm K L (IdeleClassGroup.mk L (finiteEmbedding w.1 z)) := by sorry
