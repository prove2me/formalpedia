-- Prove2me | Theorems.hex_dc.hex_9b.Thm_GlobalTheory_Published_HeckeFEModel_exists_unitary
-- name    : GlobalTheory.Published.HeckeFEModel.exists_unitary
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:43:25.495674+00:00
-- url     : https://prove2.me/theorems/dc9beb8d-3a08-5025-b059-7e4c1c332b48
-- title:
--   Hecke FEModel: exists unitary
-- statement:
--   The Hecke FEModel construction uses the exists unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsCMTypeEmbedding.lean#L66-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsCMTypeEmbedding.lean#L66-L92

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
open Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr GlobalTheory.DefU.NonTriv
variable (E : Type) [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.Published.HeckeFEModel.exists_unitary : ∃ χ : HChar E, χ.IsUnitary ∧
    χ.HasInf (fun w : InfinitePlace E => w.embedding) (fun _ => expT E) := by sorry
