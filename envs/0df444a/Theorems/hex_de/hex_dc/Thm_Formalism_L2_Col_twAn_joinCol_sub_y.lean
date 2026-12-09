-- Prove2me | Theorems.hex_de.hex_dc.Thm_Formalism_L2_Col_twAn_joinCol_sub_y
-- name    : Formalism.L2.Col.twAn_joinCol_sub_y
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T17:23:53.055175+00:00
-- url     : https://prove2.me/theorems/dedc2234-eeaa-5c57-9963-599bed299663
-- title:
--   Col: tw An join Col sub y
-- statement:
--   The Col construction uses the tw An join Col sub y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L179-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L179-L183

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}

theorem Formalism.L2.Col.twAn_joinCol_sub_y {n' c' n c : ℕ} (x₀ : HomE E n' n) (y' z : Sp E n) (v : Sp E (n' + c')) :
    joinCol (c' := c') (c := c) x₀ (y' + z) v - joinCol (c' := c') (c := c) x₀ y' v = Loc.inX E n c (atNL E (n' + c') n' v • z) := by sorry
