-- Prove2me | Theorems.hex_fd.hex_03.Thm_Formalism_L2_NTwTied_range_embB_le_type_forms
-- name    : Formalism.L2.NTwTied.range_embB_le_type_forms
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T09:59:39.084798+00:00
-- url     : https://prove2.me/theorems/fd03eb00-2d52-53d2-b1bc-faecf44f27be
-- title:
--   NTw Tied: range emb B le type forms
-- statement:
--   The NTw Tied construction uses the range emb B le type forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/WittCoreInclusionMulVecMemLatticeCompletionAtPla.lean#L206-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/WittCoreInclusionMulVecMemLatticeCompletionAtPla.lean#L206-L209

import Definitions.hex_57.hex_7a.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TwDefs
import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_52.hex_48.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedGal
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.TwC Polynomial
open scoped TensorProduct NNReal
open Formalism Formalism.L2

theorem Formalism.L2.NTwTied.range_embB_le_type_forms {D : D7} {F : TwFrame D} (T : NTwTied D F) (i : D.ntw.Tw) (j : ℕ) (b : Bool) :
    LinearMap.range (D.nexp.embB i j b) ≤ (NForms.Fm0 D i j b).restrictScalars (D.ntw.O i) := by sorry
