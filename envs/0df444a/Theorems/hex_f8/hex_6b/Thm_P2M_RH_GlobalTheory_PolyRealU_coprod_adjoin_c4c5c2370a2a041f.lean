-- Prove2me | Theorems.hex_f8.hex_6b.Thm_P2M_RH_GlobalTheory_PolyRealU_coprod_adjoin_c4c5c2370a2a041f
-- name    : P2M_RH_GlobalTheory_PolyRealU_coprod_adjoin_c4c5c2370a2a041f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:26:47.666134+00:00
-- url     : https://prove2.me/theorems/f86bbfa3-01f6-5932-8e66-abac85777c32
-- title:
--   P2 M RH Global Theory Poly Real U coprod adjoin c4c5c2370a2a041f: P2 M RH Global Theory Poly Real U coprod adjoin c4c5c2370a2a041f
-- statement:
--   The P2 M RH Global Theory Poly Real U coprod adjoin c4c5c2370a2a041f construction uses the P2 M RH Global Theory Poly Real U coprod adjoin c4c5c2370a2a041f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitaryCoordinateAlgebraDense.lean#L66-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitaryCoordinateAlgebraDense.lean#L66-L77

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_00.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitsAlgebraMap
import Definitions.hex_10.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousOfMem
import Definitions.hex_36.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryCoordinateAlgebraDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.PolyRealU
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem P2M_RH_GlobalTheory_PolyRealU_coprod_adjoin_c4c5c2370a2a041f {G : Type} [Mul G] (S : Set (G → ℂ))
    (hS : ∀ p ∈ S, ∃ (m : ℕ) (a b : Fin m → G → ℂ), (∀ i, a i ∈ Algebra.adjoin ℂ S ∧ b i ∈ Algebra.adjoin ℂ S) ∧
      ∀ x k, p (x * k) = ∑ i, a i x * b i k) :
    ∀ p ∈ Algebra.adjoin ℂ S, ∃ (m : ℕ) (a b : Fin m → G → ℂ),
      (∀ i, a i ∈ Algebra.adjoin ℂ S ∧ b i ∈ Algebra.adjoin ℂ S) ∧ ∀ x k, p (x * k) = ∑ i, a i x * b i k := by sorry

alias «GlobalTheory».«PolyRealU».«coprod_adjoin» := P2M_RH_GlobalTheory_PolyRealU_coprod_adjoin_c4c5c2370a2a041f
