-- Prove2me | Theorems.hex_ea.hex_0b.Thm_PositivityTheory_UnitarySelfGeneration_semi_local
-- name    : PositivityTheory.UnitarySelfGeneration.semi_local
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:43:32.984033+00:00
-- url     : https://prove2.me/theorems/ea0ba029-c22a-4577-92c4-0b49819b5214
-- title:
--   Unitary Self Generation: semi local
-- statement:
--   The Unitary Self Generation construction uses the semi local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/TwGSemi.lean#L116-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/TwGSemi.lean#L116-L127

import Mathlib
import Definitions.hex_de.hex_9f.Def_Formalism_HermitianLattices_HermitianLatticesProofs_UnimodUnramUnique
import Definitions.hex_f6.hex_1b.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwGSemi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct
open PositivityTheory PositivityTheory.UnitarySelfGeneration
open IsLocalRing Polynomial

theorem PositivityTheory.UnitarySelfGeneration.semi_local (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [Nontrivial R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] (σ : R →ₐ[ℤ_[p]] R) (hσ : ∀ r, σ (σ r) = r) (hθ : ∃ θ : R, IsUnit (θ - σ θ))
    (h : ∀ e : R, e * e = e → σ e = e → e = 0 ∨ e = 1) (n : ℕ) (A : Matrix (Fin n) (Fin n) R)
    (hA : (A.map σ).transpose = A) (hd : IsUnit A.det) :
    ∃ g : Matrix (Fin n) (Fin n) R, (g.map σ).transpose * A * g = 1 := by sorry
