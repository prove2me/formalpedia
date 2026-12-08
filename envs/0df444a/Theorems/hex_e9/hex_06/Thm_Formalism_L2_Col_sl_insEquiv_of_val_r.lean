-- Prove2me | Theorems.hex_e9.hex_06.Thm_Formalism_L2_Col_sl_insEquiv_of_val_r
-- name    : Formalism.L2.Col.sl_insEquiv_of_val_r
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T03:19:16.148688+00:00
-- url     : https://prove2.me/theorems/e906b65e-60f7-5b4d-bf63-897f2ce3ab11
-- title:
--   Col: sl ins Equiv of val r
-- statement:
--   The Col construction uses the sl ins Equiv of val r property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/SymLevEnt.lean#L456-L459
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/SymLevEnt.lean#L456-L459

import Mathlib
import Definitions.hex_d0.hex_25.Def_Formalism_LocalToGlobal_Columns_OcbLevIsSym
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
import Definitions.hex_c9.hex_43.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_SymLevEnt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {κ : Type} [CommRing κ] {N c k N' : ℕ} (hk : k ≤ N) (hN' : N' = N + c)

theorem Formalism.L2.Col.sl_insEquiv_of_val_r (q : Fin c) (a : Fin N') (h : a.val = k + q.val) :
    insEquiv N c k N' hk hN' a = Sum.inr q := by sorry
