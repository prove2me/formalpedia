-- Prove2me | Theorems.hex_e8.hex_18.Thm_Formalism_InvariantFactorPaths_L4_eproj_Y
-- name    : Formalism.InvariantFactorPaths.L4.eproj_Y
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T22:43:00.422364+00:00
-- url     : https://prove2.me/theorems/e818cccf-c591-492b-8462-e167fea3c25c
-- title:
--   L4: eproj Y
-- statement:
--   The L4 construction uses the eproj Y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/FockResolutionOnto/FockMonomialProofs/RestrictionMinMaxIntHolds.lean#L393-L412
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/FockResolutionOnto/FockMonomialProofs/RestrictionMinMaxIntHolds.lean#L393-L412

import Definitions.hex_98.hex_4d.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_StatementC
import Definitions.hex_c5.hex_1f.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_ResInto
import Definitions.hex_61.hex_38.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_MulEarlyLettersHolds
import Definitions.hex_39.hex_6e.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_RestrictionMinMaxIntHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.L4
open Formalism.GM Formalism.GM.M Formalism.GM.TM Formalism.GM.MeanGammaLemmas Formalism.CountingSumsFrames MvPolynomial Finset
variable {p : ℕ} [Fact p.Prime] {N r : ℕ}

theorem Formalism.InvariantFactorPaths.L4.eproj_Y [NeZero r] (LL : Letters N) {q : ℕ} (J : Fin q → ℕ) (M : Fin q → WithTop ℤ) (ρ : Fin r)
    (w : Fin r → ℤ) (e1 : ℕ) (hHP : HypP p LL ρ e1)
    (PE : MvPolynomial (Fin N × Fin r) ℚ_[p] →ₗ[ℚ_[p]] MvPolynomial (Fin N × Fin r) ℚ_[p])
    (hPE : IsEProj p LL N ρ w PE) :
    ∀ h ∈ Y p LL J M, h ∈ WtSpC p LL N univ w → PE h ∈ MMw p LL J M ρ w := by sorry
