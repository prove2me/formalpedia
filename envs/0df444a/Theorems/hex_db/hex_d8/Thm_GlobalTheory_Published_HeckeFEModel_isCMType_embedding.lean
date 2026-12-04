-- Prove2me | Theorems.hex_db.hex_d8.Thm_GlobalTheory_Published_HeckeFEModel_isCMType_embedding
-- name    : GlobalTheory.Published.HeckeFEModel.isCMType_embedding
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:43:37.820866+00:00
-- url     : https://prove2.me/theorems/dbd81c93-b58d-5100-888f-0d90b1c80da2
-- title:
--   Hecke FEModel: is CMType embedding
-- statement:
--   The Hecke FEModel construction uses the is CMType embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsCMTypeEmbedding.lean#L34-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsCMTypeEmbedding.lean#L34-L43

import Mathlib
import Definitions.hex_aa.hex_3c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeFunctionalEquationAbs_56207734e1ed91e8
import Definitions.hex_a4.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetCharEqOneOfHasWt
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_f5.hex_2d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsCMTypeEmbedding_6f94135743cd969d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.CompletedLStripBounds
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.HeckeFEModel
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.Published.HeckeFEModel.isCMType_embedding : IsCMType (fun w : InfinitePlace E => w.embedding) := by sorry
