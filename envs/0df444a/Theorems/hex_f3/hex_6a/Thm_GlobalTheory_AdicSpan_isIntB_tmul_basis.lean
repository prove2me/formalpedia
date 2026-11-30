-- Prove2me | Theorems.hex_f3.hex_6a.Thm_GlobalTheory_AdicSpan_isIntB_tmul_basis
-- name    : GlobalTheory.AdicSpan.isIntB_tmul_basis
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:47:18.438314+00:00
-- url     : https://prove2.me/theorems/f36a91a3-d0ea-544d-8939-abbddf2c510c
-- title:
--   Adic Span: is Int B tmul basis
-- statement:
--   The Adic Span construction uses the is Int B tmul basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntBTmulBasis.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntBTmulBasis.lean#L18-L23

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntBTmulBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain
open scoped TensorProduct
open GlobalTheory GlobalTheory.AdicSpan

theorem GlobalTheory.AdicSpan.isIntB_tmul_basis (v : HeightOneSpectrum ℤ) {M : Type} [AddCommGroup M] [Module ℚ M] {κ : Type}
    (b : Module.Basis κ ℚ M) (j : κ) : IsIntB v b ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] b j) := by sorry
