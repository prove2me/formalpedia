-- Prove2me | Theorems.hex_de.hex_56.Thm_Formalism_MainNotions_G_ColumnFamilies_weights_generated_dominated
-- name    : Formalism.MainNotions.G.ColumnFamilies.weights_generated_dominated
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:37:05.646172+00:00
-- url     : https://prove2.me/theorems/de56961b-0204-5792-9227-f48fb60b3f5b
-- title:
--   Column Families: weights generated dominated
-- statement:
--   The Column Families construction uses the weights generated dominated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/LiePolarizationDerEqZeroOfDisjoint.lean#L112-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/LiePolarizationDerEqZeroOfDisjoint.lean#L112-L143

import Definitions.hex_d9.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LowerSetTypesSpan
import Definitions.hex_f9.hex_68.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_AdmissibleWordBasis
import Definitions.hex_bd.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_GeneratedWeightLemmaOfReducibility
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Definitions.hex_c1.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ContravariantOrthogonalityHolds
import Definitions.hex_7c.hex_66.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorSelfAdjoint
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints
variable {R : Type} [Field R] [CharZero R] {N : ℕ} (LL : Letters (Fin N)) {n : ℕ} (S : Set (Fin N))

theorem Formalism.MainNotions.G.ColumnFamilies.weights_generated_dominated (D : Formalism.BasicNotions.D7) {e : (Fin n → ℤ) → Module.End R (MvPolynomial (Fin N × Fin n) R)}
    (sys : DecSys (isoSub (glOps R n LL S)) e) (G : MvPolynomial (Fin N × Fin n) R) (pi : Set (Fin n → ℤ))
    (h : ∀ mu, e mu G ≠ 0 → mu ∈ pi) :
    ∀ ν ∈ polWts LL S (polGenSub R LL S G), ∃ lam ∈ pi, DomLE ν lam := by sorry
