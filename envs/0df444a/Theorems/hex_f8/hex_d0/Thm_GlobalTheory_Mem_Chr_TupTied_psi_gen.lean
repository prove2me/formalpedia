-- Prove2me | Theorems.hex_f8.hex_d0.Thm_GlobalTheory_Mem_Chr_TupTied_psi_gen
-- name    : GlobalTheory.Mem.Chr.TupTied.psi_gen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:50:44.70706+00:00
-- url     : https://prove2.me/theorems/f8d03e9c-c79a-5c82-acdf-eff38dc2c67c
-- title:
--   Tup Tied: psi gen
-- statement:
--   The Tup Tied construction uses the psi gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/TrueColumnChoicesHeckeCharReferenceEqOne.lean#L82-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/TrueColumnChoicesHeckeCharReferenceEqOne.lean#L82-L86

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_6f.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsUnitaryOfOrder
import Definitions.hex_36.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TrueColumnChoicesHeckeCharReferenceEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr
open Formalism.BasicNotions Formalism.FrobeniusOrbits

theorem GlobalTheory.Mem.Chr.TupTied.psi_gen {D : D7} {C : CharFrame D} {nch : NChoice D} (Tp : TupTied D C nch) (w : D.what₂.places.Pl) :
    ∃ Q, IsPsi (D.what₂.places.resChar w) Q (Tp.psi w) := by sorry
