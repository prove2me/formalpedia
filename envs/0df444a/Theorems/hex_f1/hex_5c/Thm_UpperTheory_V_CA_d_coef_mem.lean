-- Prove2me | Theorems.hex_f1.hex_5c.Thm_UpperTheory_V_CA_d_coef_mem
-- name    : UpperTheory.V.CA.d_coef_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:45:09.801651+00:00
-- url     : https://prove2.me/theorems/f15c6a34-37e4-445a-bae2-f0adac01ebb2
-- title:
--   CA: d coef mem
-- statement:
--   The CA construction uses the d coef mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/DCoefMem.lean#L65-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/DCoefMem.lean#L65-L78

import Definitions.hex_e1.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_OfDetToDet
import Definitions.hex_e3.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_IsLocalHom
import Definitions.hex_1d.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DAmitsur
import Definitions.hex_2d.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DPoly
import Definitions.hex_ac.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DCoefMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct IsLocalRing Polynomial UpperTheory.V.W UpperTheory.V.Alg UpperTheory.V.CA

theorem UpperTheory.V.CA.d_coef_mem :
    ∀ {n : ℕ} {A E : Type} [CommRing A] [Ring E] [Algebra A E] (D : Det n A E) (M : Submonoid E) (A₀ : Subring A), (∀ x ∈ M, ∀ i, 1 ≤ i → i ≤ n → D.lam i x ∈ A₀) → ∀ {ι : Type} [Fintype ι] (x : ι → E), (∀ a, x a ∈ M) → ∀ α, MvPolynomial.coeff α (D.poly x) ∈ A₀ := by sorry
