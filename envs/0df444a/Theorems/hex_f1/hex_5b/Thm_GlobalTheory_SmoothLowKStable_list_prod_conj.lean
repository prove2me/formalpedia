-- Prove2me | Theorems.hex_f1.hex_5b.Thm_GlobalTheory_SmoothLowKStable_list_prod_conj
-- name    : GlobalTheory.SmoothLowKStable.list_prod_conj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:58:20.38722+00:00
-- url     : https://prove2.me/theorems/f15b53b6-55c2-58d5-8f2c-dfb83faad1db
-- title:
--   Smooth Low KStable: list prod conj
-- statement:
--   The Smooth Low KStable construction uses the list prod conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LowestKTypeSmoothVectorsIsKStable.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LowestKTypeSmoothVectorsIsKStable.lean#L14-L20

import Mathlib
import Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_3f.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowestKTypeSmoothVectorsIsKStable
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
open GlobalTheory GlobalTheory.SmoothLowKStable
open Formalism.MainNotions.S GlobalTheory.GardingVec

theorem GlobalTheory.SmoothLowKStable.list_prod_conj {n : ℕ} {g h : Matrix (Fin n) (Fin n) ℂ} (hgh : g * h = 1)
    (l : List (Matrix (Fin n) (Fin n) ℂ)) : l.prod * g = g * (l.map fun x => h * x * g).prod := by sorry
