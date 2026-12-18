-- Prove2me | Theorems.hex_ec.hex_69.Thm_GlobalTheory_T_cm_abelian_type_propagation
-- name    : GlobalTheory.T.cm_abelian_type_propagation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T23:46:14.851747+00:00
-- url     : https://prove2.me/theorems/ec6995a3-2fa3-5888-bcbb-3127d1fd00ba
-- title:
--   T: cm abelian type propagation
-- statement:
--   The T construction uses the cm abelian type propagation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmAbelianTypePropagationStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmAbelianTypePropagationStatement.lean#L6-L7

import Mathlib
import Definitions.hex_87.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmAbelianTypePropagation
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmAbelianTypePropagationStatement
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.GroupBplus
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cm_abelian_type_propagation : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] (t : SAB H (Sp k)), IsOfType Dw t → ∃ GG act pol θ ε τ, IsPropG (p := p) Dw t GG act pol θ ε τ := by sorry
