-- Prove2me | Theorems.hex_ed.hex_5c.Thm_GlobalTheory_HeckeRational_embE_mem_cmMax
-- name    : GlobalTheory.HeckeRational.embE_mem_cmMax
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:23:25.044653+00:00
-- url     : https://prove2.me/theorems/ed5ccbc9-1c1c-51e0-9f54-50ef1ba0f87a
-- title:
--   Hecke Rational: emb E mem cm Max
-- statement:
--   The Hecke Rational construction uses the emb E mem cm Max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ReprMemOfBasisRational.lean#L66-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ReprMemOfBasisRational.lean#L66-L69

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_c9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemCmComplexOfPow
import Definitions.hex_8d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HasRatBasisOfAct
import Definitions.hex_33.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoefActionReprMemSubfield
import Definitions.hex_2e.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ReprMemOfBasisRational
import Theorems.hex_ea.hex_a7.Thm_Formalism_L2_Host_HostTied_embE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.DIV Formalism.IndefR.Links NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HeckeRational
open Formalism.DivisionValues Formalism.IndefR Formalism.IndefR.Bridge Formalism.L2.Theta
open scoped TensorProduct
variable {D : D7}

theorem GlobalTheory.HeckeRational.embE_mem_cmMax (x : D.host.E) : D.embE x ∈ cmMax D.what₂.LL := by sorry
