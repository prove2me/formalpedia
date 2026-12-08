-- Prove2me | Theorems.hex_de.hex_fc.Thm_Formalism_L2_Col_clsCrd_eq
-- name    : Formalism.L2.Col.clsCrd_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T01:00:51.309851+00:00
-- url     : https://prove2.me/theorems/defca474-8bf0-53c0-bbef-26dd86c21099
-- title:
--   Col: cls Crd eq
-- statement:
--   The Col construction uses the cls Crd eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedCrd.lean#L45-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedCrd.lean#L45-L53

import Definitions.hex_e5.hex_d2.Def_Formalism_LocalToGlobal_Columns_WordFin
import Definitions.hex_7d.hex_65.Def_Formalism_LocalToGlobal_Columns_TiedCB
import Definitions.hex_f8.hex_b1.Def_Formalism_LocalToGlobal_Columns_TiedCrd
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {d : ColDat} (a : ColArgs d)

theorem Formalism.L2.Col.clsCrd_eq (u : d.what₂.Word) (i : ℕ) (hi : i ≤ d.R.m) (c : StCl (Pr := d.Pr) d.W d.lev u i) :
    CF.clsCrd (d.colRec a) u i hi c = (d.repr u i c).1.L := by sorry
