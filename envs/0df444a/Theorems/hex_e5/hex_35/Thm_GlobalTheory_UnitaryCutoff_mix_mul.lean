-- Prove2me | Theorems.hex_e5.hex_35.Thm_GlobalTheory_UnitaryCutoff_mix_mul
-- name    : GlobalTheory.UnitaryCutoff.mix_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:55:15.403314+00:00
-- url     : https://prove2.me/theorems/e5352236-ddce-5958-8f67-274b6709f096
-- title:
--   Unitary Cutoff: mix mul
-- statement:
--   The Unitary Cutoff construction uses the mix mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdempotentCutoffTendstoAdelicUnitary.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdempotentCutoffTendstoAdelicUnitary.lean#L26-L29

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_e8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialOfLocal
import Definitions.hex_b1.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentCutoffTendstoAdelicUnitary
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct
open Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.UnitaryCutoff
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.UnitaryCutoff.mix_mul {e : R} (he : e * e = e) (A B : Matrix ι ι R) :
    mix e A * mix e B = e • (A * B) + (1 - e) • (1 : Matrix ι ι R) := by sorry
