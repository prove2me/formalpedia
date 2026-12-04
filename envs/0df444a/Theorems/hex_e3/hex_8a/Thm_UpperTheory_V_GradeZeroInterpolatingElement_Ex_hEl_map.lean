-- Prove2me | Theorems.hex_e3.hex_8a.Thm_UpperTheory_V_GradeZeroInterpolatingElement_Ex_hEl_map
-- name    : UpperTheory.V.GradeZeroInterpolatingElement.Ex.hEl_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:37:25.233579+00:00
-- url     : https://prove2.me/theorems/e38a92ce-b042-5eea-822a-5527383c0f45
-- title:
--   Ex: h El map
-- statement:
--   The Ex construction uses the h El map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/ExDefs.lean#L111-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/ExDefs.lean#L111-L113

import Definitions.hex_d2.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ResidueCharMemLevelPrimes
import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_64.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_Graded
import Definitions.hex_31.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoSqz
import Definitions.hex_40.hex_9f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ExDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV
open UpperTheory UpperTheory.V UpperTheory.V.GradeZeroInterpolatingElement
open UpperTheory.V.GradeZeroInterpolatingElement.Ex
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c)
  {R : Type} [CommRing R] [Algebra c.O R] [IsCO c.O R] {R' : Type} [CommRing R'] [Algebra c.O R'] [IsCO c.O R']

theorem UpperTheory.V.GradeZeroInterpolatingElement.Ex.hEl_map (f : R →ₐ[c.O] R') (ρ : Lift c.O D.rbar R) (i j : Fin 4) :
    D.hEl (ρ.map f).hom i j = f (D.hEl ρ.hom i j) := by sorry
