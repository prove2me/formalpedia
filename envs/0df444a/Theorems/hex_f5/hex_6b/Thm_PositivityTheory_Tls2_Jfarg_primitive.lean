-- Prove2me | Theorems.hex_f5.hex_6b.Thm_PositivityTheory_Tls2_Jfarg_primitive
-- name    : PositivityTheory.Tls2.Jfarg.primitive
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:09:07.224605+00:00
-- url     : https://prove2.me/theorems/f56b51e5-219d-5982-abe0-07afab9a724a
-- title:
--   Jfarg: primitive
-- statement:
--   The Jfarg construction uses the primitive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/FarguesExactness/FarguesExactOfPrismatic.lean#L32-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/FarguesExactness/FarguesExactOfPrismatic.lean#L32-L54

import Mathlib
import Definitions.hex_10.hex_57.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__FarguesExact_8dfc01677d2de86a
import Definitions.hex_c0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTatePairingSandwich
import Definitions.hex_bb.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegrallyClosedInOfIntegers
import Definitions.hex_b3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateSandwichOfPrismaticDieudonneStatement
import Definitions.hex_ad.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupOmegaFiniteFreeAndPSqMemDlogSpanStatement
import Definitions.hex_a9.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeAtOfPrismaticDieudonneAt
import Definitions.hex_eb.hex_a8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCobOneOfIntegral_e8a0983066bf6169
import Definitions.hex_83.hex_ec.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FarguesExactness_FarguesExactOfPrismatic
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct GlobalTheory GlobalTheory.PDivGroup
open PositivityTheory PositivityTheory.Tls2 PositivityTheory.Tls2.Jfarg

theorem PositivityTheory.Tls2.Jfarg.primitive {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] {ζ : ℕ → O} (h0 : ζ 0 = 1)
    (h : ∀ n, ζ (n + 1) ^ p = ζ n) (h1 : ζ 1 ≠ 1) (n : ℕ) : IsPrimitiveRoot (ζ n) (p ^ n) := by sorry
