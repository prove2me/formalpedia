-- Prove2me | Theorems.hex_f3.hex_96.Thm_Formalism_MainNotions_LetterSubstitution_lam1S_pderiv_and_X_mul_le_add_indicator
-- name    : Formalism.MainNotions.LetterSubstitution.lam1S_pderiv_and_X_mul_le_add_indicator
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T06:32:52.186672+00:00
-- url     : https://prove2.me/theorems/f3961f61-e3f8-59fc-8c50-a003228f4eec
-- title:
--   Letter Substitution: lam1 S pderiv and X mul le add indicator
-- statement:
--   The Letter Substitution construction uses the lam1 S pderiv and X mul le add indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialSupport/Lam1SPderivAndXMulLeAddIndicator.lean#L15-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialSupport/Lam1SPderivAndXMulLeAddIndicator.lean#L15-L34

import Definitions.hex_bd.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialSupport_SupportSubNuSet
import Definitions.hex_91.hex_2c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialSupport_Lam1SPderivAndXMulLeAddIndicator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.LetterSubstitution
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.PairMembershipBlocks
variable {R : Type} [CommRing R] {ι : Type} {n : ℕ} [NeZero n] (LL : Letters ι) (S : Set ι)

theorem Formalism.MainNotions.LetterSubstitution.lam1S_pderiv_and_X_mul_le_add_indicator (x0 : ι) (b : Fin n) (Fp : MvPolynomial (ι × Fin n) R) :
    lam1S LL S (pderiv (x0, b) Fp) ≤ lam1S LL S Fp + (((if x0 ∈ S then 1 else 0 : ℤ)) : WithBot ℤ) ∧
    lam1S LL S (X (x0, b) * Fp) ≤ lam1S LL S Fp + (((if x0 ∈ S then 1 else 0 : ℤ)) : WithBot ℤ) ∧
    lam1S LL S (X (x0, b) * pderiv (x0, b) Fp) ≤ lam1S LL S Fp + (((if x0 ∈ S then 1 else 0 : ℤ)) : WithBot ℤ) := by sorry
