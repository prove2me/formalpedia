-- Prove2me | Theorems.hex_f5.hex_1a.Thm_GlobalTheory_LatVac_finTens_zero
-- name    : GlobalTheory.LatVac.finTens_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:31:35.936545+00:00
-- url     : https://prove2.me/theorems/f51a3278-c8e8-5066-8ef2-de472fd78fc6
-- title:
--   Lat Vac: fin Tens zero
-- statement:
--   The Lat Vac construction uses the fin Tens zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/FinTensMemLatO.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/FinTensMemLatO.lean#L32-L34

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinTensMemLatO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LatVac
variable {D : D7}

theorem GlobalTheory.LatVac.finTens_zero {m n : ℕ} (α : Af D.host.F) :
    finTens α (0 : Matrix (Fin m) (Fin n) D.host.E) = 0 := by sorry
