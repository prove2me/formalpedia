-- Prove2me | Theorems.hex_fe.hex_19.Thm_Formalism_L2_Col_thl_posDef_sum
-- name    : Formalism.L2.Col.thl_posDef_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:49:42.476753+00:00
-- url     : https://prove2.me/theorems/fe19678e-8400-58f4-bc60-dab6a2141f2b
-- title:
--   Col: thl pos Def sum
-- statement:
--   The Col construction uses the thl pos Def sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ToHLatLemmas.lean#L203-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ToHLatLemmas.lean#L203-L222

import Mathlib
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_dc.hex_f7.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ClassSumDualGeOfFamily
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_0f.hex_89.Def_Formalism_LocalToGlobal_Columns_RowFormsGood
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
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
open Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory

theorem Formalism.L2.Col.thl_posDef_sum {ι κ γ : Type} [Fintype ι] [Fintype κ] [Fintype γ] (a : γ → ℂ) (ha : ∀ c, 0 < a c)
    (G : Matrix κ κ ℂ) (hG : G.PosDef) (P : γ → Matrix κ ι ℂ) (hinj : ∀ x, (∀ c, P c *ᵥ x = 0) → x = 0) :
    (∑ c, a c • ((P c)ᴴ * G * P c)).PosDef := by sorry
