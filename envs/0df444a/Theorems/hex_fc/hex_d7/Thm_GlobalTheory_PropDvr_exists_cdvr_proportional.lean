-- Prove2me | Theorems.hex_fc.hex_d7.Thm_GlobalTheory_PropDvr_exists_cdvr_proportional
-- name    : GlobalTheory.PropDvr.exists_cdvr_proportional
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:14:27.596688+00:00
-- url     : https://prove2.me/theorems/fcd72587-2423-5734-9d79-b9656b72eeef
-- title:
--   Prop Dvr: exists cdvr proportional
-- statement:
--   The Prop Dvr construction uses the exists cdvr proportional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompleteDvrWithProportionalValuations.lean#L8-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompleteDvrWithProportionalValuations.lean#L8-L15

import Mathlib
import Definitions.hex_6e.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCdvrDominating
import Definitions.hex_5e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrOfDimOne
import Definitions.hex_f9.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteDvrWithProportionalValuations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.PropDvr

theorem GlobalTheory.PropDvr.exists_cdvr_proportional : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] [CharZero R] (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (ϖ : V), Irreducible ϖ → ∀ ψ : R →+* V, IsLocalHom ψ → ∀ (I : Type) [Finite I] (a : I → R) (k : I → ℕ), (∀ i, Associated (ψ (a i)) (ϖ ^ k i)) → ∃ (W : Type) (_ : CommRing W) (_ : IsDomain W) (_ : IsDiscreteValuationRing W) (ϖ' : W) (ψ' : R →+* W) (m m' : ℕ) (k' : I → ℕ), IsAdicComplete (maximalIdeal W) W ∧ Irreducible ϖ' ∧ Function.Injective ψ' ∧ IsLocalHom ψ' ∧ 1 ≤ m ∧ 1 ≤ m' ∧ ∀ i, Associated (ψ' (a i)) (ϖ' ^ k' i) ∧ m * k' i = m' * k i := by sorry
