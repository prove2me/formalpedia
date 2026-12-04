-- Prove2me | Theorems.hex_f4.hex_a7.Thm_GlobalTheory_JSW_KirFin_superDiag_mir
-- name    : GlobalTheory.JSW.KirFin.superDiag_mir
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T17:52:07.935291+00:00
-- url     : https://prove2.me/theorems/f4a7f91f-1d20-5b68-bcb7-71766cd87ce0
-- title:
--   Kir Fin: super Diag mir
-- statement:
--   The Kir Fin construction uses the super Diag mir property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqOnMirabolicFin.lean#L269-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqOnMirabolicFin.lean#L269-L277

import Mathlib
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_82.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantAddChar
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_49.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqOnMirabolicFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology GlobalTheory.SmGL GlobalTheory.Whittaker
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.KirFin
variable {F : Type} [NormedField F]
variable {m : ℕ}

theorem GlobalTheory.JSW.KirFin.superDiag_mir (u : GL (Fin (m + 1)) F) (x : Fin (m + 1) → F) :
    superDiag (mir u x) = superDiag u + x (Fin.last m) := by sorry
