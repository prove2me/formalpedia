-- Prove2me | Theorems.hex_f0.hex_4f.Thm_GlobalTheory_Proof_NormalFormAtPrime_intAt_inv_pow_anti
-- name    : GlobalTheory.Proof.NormalFormAtPrime.intAt_inv_pow_anti
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:22:00.292638+00:00
-- url     : https://prove2.me/theorems/f04fc0b4-561e-5ff8-904d-41d5c2cd218f
-- title:
--   Normal Form At Prime: int At inv pow anti
-- statement:
--   The Normal Form At Prime construction uses the int At inv pow anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormalFormAtPrime.lean#L73-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormalFormAtPrime.lean#L73-L80

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_a3.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SandwichNormalForm
import Definitions.hex_08.hex_ac.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_NormalFormInclusion
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.NormalFormAtPrime
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.Proof.NormalFormAtPrime.intAt_inv_pow_anti {P : HeightOneSpectrum (𝓞 E)} {B B' : ℕ} (h : B ≤ B') {a : E}
    (ha : IntAt P (((qOf P : E) ^ B')⁻¹ * a)) : IntAt P (((qOf P : E) ^ B)⁻¹ * a) := by sorry
