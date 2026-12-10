-- Prove2me | Theorems.hex_f9.hex_2d.Thm_Formalism_L2_Col_fvTied
-- name    : Formalism.L2.Col.fvTied
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T17:17:29.467038+00:00
-- url     : https://prove2.me/theorems/f92d2af1-82da-51f2-9908-6995d65c0ef8
-- title:
--   Col: fv Tied
-- statement:
--   The Col construction uses the fv Tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedFv.lean#L191-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedFv.lean#L191-L195

import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_TiedLv
import Definitions.hex_58.hex_a8.Def_Formalism_LocalToGlobal_Columns_RecLevelLocF
import Definitions.hex_97.hex_af.Def_Formalism_LocalToGlobal_Columns_TiedFv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.UG.P
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {d : ColDat} (a : ColArgs d)
set_option maxHeartbeats 1000000

theorem Formalism.L2.Col.fvTied (hS : SpStd d.toColBase) (hH : HostHyp d) (hP : PtSurj d) (u : d.what₂.Word) (i : ℕ) (hi : i ≤ d.R.m) :
    CF.FvTie (levelAgreement a hS hH u i hi) (classAgreement a hS hH hP u i hi) (formModuleEquivAtPlace a hS hH hP u i hi) := by sorry
