-- Prove2me | Theorems.hex_dd.hex_20.Thm_P2M_GlobalTheory_FlatCore_HorizMul_horizGen_rmul__a6b45aea91c1
-- name    : P2M_GlobalTheory_FlatCore_HorizMul_horizGen_rmul__a6b45aea91c1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:47:57.189058+00:00
-- url     : https://prove2.me/theorems/dd20bb26-a59a-5a9e-8bcc-7880acc431ff
-- title:
--   P2 M Global Theory Flat Core Horiz Mul horiz Gen rmul  a6b45aea91c1: P2 M Global Theory Flat Core Horiz Mul horiz Gen rmul  a6b45aea91c1
-- statement:
--   The P2 M Global Theory Flat Core Horiz Mul horiz Gen rmul  a6b45aea91c1 construction uses the P2 M Global Theory Flat Core Horiz Mul horiz Gen rmul  a6b45aea91c1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HorizGenZpowMulMemSS.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HorizGenZpowMulMemSS.lean#L35-L39

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_fa.hex_13.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_BddSecMulAndConstTermMul
import Definitions.hex_33.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HorizGenZpowMulMemSS
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlatCore GlobalTheory.FlatCore.HorizMul
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt
  GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem P2M_GlobalTheory_FlatCore_HorizMul_horizGen_rmul__a6b45aea91c1 {Ψ : Finset (E →+* ℂ)} (τ : Ψ) (x b : Frame Ψ r) :
    horizGen τ (rmul x b) = horizGen τ x * horizGen τ b := by sorry

alias «GlobalTheory».«FlatCore».«HorizMul».«horizGen_rmul'» := P2M_GlobalTheory_FlatCore_HorizMul_horizGen_rmul__a6b45aea91c1
