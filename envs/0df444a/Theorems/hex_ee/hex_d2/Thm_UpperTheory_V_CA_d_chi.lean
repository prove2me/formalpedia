-- Prove2me | Theorems.hex_ee.hex_d2.Thm_UpperTheory_V_CA_d_chi
-- name    : UpperTheory.V.CA.d_chi
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:10:11.393084+00:00
-- url     : https://prove2.me/theorems/eed272c0-382d-42ee-89a0-ff455d600f2d
-- title:
--   CA: d chi
-- statement:
--   The CA construction uses the d chi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/HomTwo.lean#L54-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/HomTwo.lean#L54-L97

import Definitions.hex_e1.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_OfDetToDet
import Definitions.hex_e3.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_IsLocalHom
import Definitions.hex_2d.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DPoly
import Definitions.hex_74.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_HomTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct IsLocalRing Polynomial UpperTheory.V.W UpperTheory.V.Alg UpperTheory.V.CA

theorem UpperTheory.V.CA.d_chi :
    ∀ {n : ℕ} {A E : Type} [CommRing A] [Ring E] [Algebra A E] (D : Det n A E) (x : E), D.lam 0 x = 1 ∧ D.chi x = ∑ i ∈ Finset.range (n + 1), C ((-1) ^ i * D.lam i x) * X ^ (n - i) ∧ D.D A[X] (1 + X ⊗ₜ x) = ∑ i ∈ Finset.range (n + 1), C (D.lam i x) * X ^ i ∧ D.lam n x = D.val x ∧ (D.chi x).Monic ∧ (D.chi x).natDegree ≤ n ∧ ∀ (a : A) (i : ℕ), i ≤ n → D.lam i (a • x) = a ^ i * D.lam i x := by sorry
