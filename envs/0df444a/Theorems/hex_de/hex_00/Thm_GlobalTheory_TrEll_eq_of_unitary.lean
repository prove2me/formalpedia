-- Prove2me | Theorems.hex_de.hex_00.Thm_GlobalTheory_TrEll_eq_of_unitary
-- name    : GlobalTheory.TrEll.eq_of_unitary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:44:18.940925+00:00
-- url     : https://prove2.me/theorems/de00876c-5508-5d0e-b44c-fbb0412565e6
-- title:
--   Tr Ell: eq of unitary
-- statement:
--   The Tr Ell construction uses the eq of unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NormClassesIffConjUnitaryTorusEllipticElements.lean#L150-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NormClassesIffConjUnitaryTorusEllipticElements.lean#L150-L160

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_b6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormClassesIffConjUnitaryTorusEllipticElements
import Theorems.hex_39.hex_94.Thm_P2M_Formalism_DivisionValues_ReductionFirst_InS_star__e6df83696a45

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory GlobalTheory.TrEll
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {r n : ℕ} {P : PPol σ r}
  {k : Type} [CommRing k] [Algebra F k]
variable {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.TrEll.eq_of_unitary [NumberField E] {x x' : k ⊗[F] Fld P} {φ φ' : (k ⊗[F] Fld P) ≃ₗ[k ⊗[F] E] (Fin n → k ⊗[F] E)}
    (h : IsIsom P k J x φ) (h' : IsIsom P k J x' φ') (G : Matrix (Fin n) (Fin n) (k ⊗[F] E))
    (hu : Formalism.UG.cT (sigR k σ) G * JR k J * G = JR k J) (c : k ⊗[F] Fld P)
    (hc : ∀ y, G *ᵥ φ y = φ' (c * y)) : x = x' * c * sigR k (star' P) c := by sorry
