-- Prove2me | Theorems.hex_fb.hex_97.Thm_GlobalTheory_NormSum_IntOver_eps_mul_mem
-- name    : GlobalTheory.NormSum.IntOver.eps_mul_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:32:12.271319+00:00
-- url     : https://prove2.me/theorems/fb973f96-e2ea-5091-bd86-d4e589a216fa
-- title:
--   Int Over: eps mul mem
-- statement:
--   The Int Over construction uses the eps mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimeIsIntegralOverStandardLatticeStabilis.lean#L19-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimeIsIntegralOverStandardLatticeStabilis.lean#L19-L46

import Mathlib
import Definitions.hex_aa.hex_37.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ExistsSmallSpherical
import Definitions.hex_83.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeIsIntegralOverStandardLatticeStabilis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.UG Formalism.UG.P Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped TensorProduct
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.IntOver
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)

theorem GlobalTheory.NormSum.IntOver.eps_mul_mem (v : HeightOneSpectrum (𝓞 F)) (m : ℕ) (hm : (m : 𝓞 F) ∉ v.asIdeal) (x : 𝒜)
    (hx : (m : 𝒜) * x ∈ 𝒮) : afsplitEps E v * x ∈ 𝒮 := by sorry
