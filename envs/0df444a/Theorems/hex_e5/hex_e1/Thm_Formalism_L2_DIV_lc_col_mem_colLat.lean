-- Prove2me | Theorems.hex_e5.hex_e1.Thm_Formalism_L2_DIV_lc_col_mem_colLat
-- name    : Formalism.L2.DIV.lc_col_mem_colLat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T06:05:32.065021+00:00
-- url     : https://prove2.me/theorems/e5e1dae6-1fa5-475c-bd75-075087e54597
-- title:
--   DIV: lc col mem col Lat
-- statement:
--   The DIV construction uses the lc col mem col Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/LatticeBasisExistsHolds.lean#L217-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/LatticeBasisExistsHolds.lean#L217-L218

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_4b.hex_36.Def_Lemmata_GeneralBFactSecondBisAlt_Imports
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.L2.Col
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem Formalism.L2.DIV.lc_col_mem_colLat (B : GL (Fin n) K) (j : Fin n) :
    (fun a : Fin n => (B : Matrix (Fin n) (Fin n) K) a j) ∈ colLat B := by sorry
