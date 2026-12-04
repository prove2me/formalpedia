-- Prove2me | Theorems.hex_f7.hex_20.Thm_Formalism_L2_Col_rf_hform_one
-- name    : Formalism.L2.Col.rf_hform_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:10:54.755154+00:00
-- url     : https://prove2.me/theorems/f7208273-0997-56a3-a1a4-56c7c86dc265
-- title:
--   Col: rf hform one
-- statement:
--   The Col construction uses the rf hform one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsGood.lean#L116-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsGood.lean#L116-L126

import Mathlib
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_0f.hex_89.Def_Formalism_LocalToGlobal_Columns_RowFormsGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {X : Fields} {n : ℕ} (lam : X.Tau → DomWeight n) {D : Type} (L : D → Submodule (𝓞 X.E) (Sp X.E n))

theorem Formalism.L2.Col.rf_hform_one (x y : Sp X.E n) : Formalism.UG.hform (starRingEnd X.E) (1 : Matrix (Fin n) (Fin n) X.E) x y = hStd X.E n x y := by sorry
