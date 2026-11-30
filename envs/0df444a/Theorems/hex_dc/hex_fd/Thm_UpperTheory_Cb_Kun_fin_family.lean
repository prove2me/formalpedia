-- Prove2me | Theorems.hex_dc.hex_fd.Thm_UpperTheory_Cb_Kun_fin_family
-- name    : UpperTheory.Cb.Kun.fin_family
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:32:36.46005+00:00
-- url     : https://prove2.me/theorems/dcfdec27-ca6b-5bdf-9215-be57185491e5
-- title:
--   Kun: fin family
-- statement:
--   The Kun construction uses the fin family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/BicechCohomologyKunnethDecomposition.lean#L524-L538
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/BicechCohomologyKunnethDecomposition.lean#L524-L538

import Mathlib
import Definitions.hex_f5.hex_68.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BicechC
import Definitions.hex_28.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechAndTotalDifferentialAdditiveSquareZero
import Definitions.hex_b6.hex_b2.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BicechCohomologyKunnethDecomposition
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
open GlobalTheory.PD
open scoped TensorProduct
open UpperTheory UpperTheory.Cb UpperTheory.Cb.Kun
variable {k : Type} [Field k] {ι κ : Type} [LinearOrder ι] [LinearOrder κ]
  {E E' E'' : Type} [AddCommGroup E] [Module k E] [AddCommGroup E'] [Module k E'] [AddCommGroup E''] [Module k E'']

theorem UpperTheory.Cb.Kun.fin_family {M : Type} [AddCommGroup M] [Module k M] (S : Set M) (hS : ∀ (c : k), ∀ x ∈ S, c • x ∈ S) {x : M}
    (hx : x ∈ Submodule.span k S) : ∃ (m : ℕ) (f : Fin m → M), (∀ l, f l ∈ S) ∧ x = ∑ l, f l := by sorry
