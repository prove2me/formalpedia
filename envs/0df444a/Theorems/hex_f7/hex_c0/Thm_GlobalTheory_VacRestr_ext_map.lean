-- Prove2me | Theorems.hex_f7.hex_c0.Thm_GlobalTheory_VacRestr_ext_map
-- name    : GlobalTheory.VacRestr.ext_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T20:48:31.365743+00:00
-- url     : https://prove2.me/theorems/f7c0901f-2241-535f-97ac-f39d58ec6906
-- title:
--   Vac Restr: ext map
-- statement:
--   The Vac Restr construction uses the ext map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeCoordinateInjectionDarboux.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeCoordinateInjectionDarboux.lean#L20-L26

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_9a.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormBaseChangeMatrix
import Definitions.hex_14.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCoordinateInjectionDarboux
import Theorems.hex_2f.hex_ba.Thm_GlobalTheory_AmpleLocal_Sc_extend
import Theorems.hex_2f.hex_b5.Thm_GlobalTheory_Mem_CovolTransport_ext_map
import Theorems.hex_ce.hex_b8.Thm_GlobalTheory_Mem_InfGroup_ext_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.VacRestr
variable {α β : Type} {j : α → β}

theorem GlobalTheory.VacRestr.ext_map {M N : Type} [Zero M] [Zero N] (hj : Function.Injective j) (g : M → N) (hg : g 0 = 0) (y : α → M) :
    (fun k => g (Function.extend j y 0 k)) = Function.extend j (fun i => g (y i)) 0 := by sorry
