-- Prove2me | Theorems.hex_ec.hex_05.Thm_UpperTheory_bideterminant_row_weight_dominance
-- name    : UpperTheory.bideterminant_row_weight_dominance
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:27:07.125399+00:00
-- url     : https://prove2.me/theorems/ec059fcc-ca28-433d-b6f6-f6bb98903904
-- title:
--   Upper Theory: bideterminant row weight dominance
-- statement:
--   The Upper Theory construction uses the bideterminant row weight dominance property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/BideterminantRowWeightDominance.lean#L139-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/BideterminantRowWeightDominance.lean#L139-L223

import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_62.hex_8b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_BideterminantRowWeightDominance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility

theorem UpperTheory.bideterminant_row_weight_dominance :
    ∀ (n K : ℕ) (sz : Fin K → ℕ) (hsz : ∀ k, sz k ≤ n) (I : ∀ k, Fin (sz k) → Fin n), (∀ k, StrictMono (I k)) → (∀ a : Fin n → ℤ, Antitone a → ∑ i, a i * (shapeDeg sz (Fin.rev i) : ℤ) ≤ ∑ i, a i * (rowWt (bidetExp sz hsz I) i : ℤ)) ∧ (∑ i : Fin n, ((n : ℤ) - 1 - (i : ℕ)) * (rowWt (bidetExp sz hsz I) i : ℤ) ≤ ∑ i : Fin n, ((n : ℤ) - 1 - (i : ℕ)) * (shapeDeg sz (Fin.rev i) : ℤ) → ∀ k p, (I k p : ℕ) + sz k = n + p) ∧ ((∀ k p, (I k p : ℕ) + sz k = n + p) → (∀ i, rowWt (bidetExp sz hsz I) i = shapeDeg sz (Fin.rev i)) ∧ ∀ (K' : ℕ) (sz' : Fin K' → ℕ) (hsz' : ∀ k, sz' k ≤ n) (I' : ∀ k, Fin (sz' k) → Fin n), (∀ k p, (I' k p : ℕ) + sz' k = n + p) → (shapeDeg sz' : Fin n → ℕ) = shapeDeg sz → bidetExp sz' hsz' I' = bidetExp sz hsz I) := by sorry
