-- Prove2me | Theorems.hex_f4.hex_f5.Thm_UpperTheory_Gal_W2_Wit_Sys_r_nsmul
-- name    : UpperTheory.Gal.W2.Wit.Sys.r_nsmul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T22:58:44.778487+00:00
-- url     : https://prove2.me/theorems/f4f55167-9eda-5d21-961a-09373ed94749
-- title:
--   Sys: r nsmul
-- statement:
--   The Sys construction uses the r nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/WitMain.lean#L24-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/WitMain.lean#L24-L24

import Definitions.hex_50.hex_20.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_WitSys
import Definitions.hex_e1.hex_3c.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_PLatticeSaturatedAndCofinite
import Definitions.hex_7e.hex_92.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_IntegralUnitCongrCoprimeIntMod
import Definitions.hex_71.hex_9e.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_FiniteFreeOfBoundedDenominatorsLattice
import Definitions.hex_c6.hex_ec.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsDenominatorOfLattice
import Definitions.hex_0b.hex_a7.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_LatticeSaturatedAtPAndPrimeToP
import Definitions.hex_a9.hex_a1.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsDivOfREqSmulCompletedLattice
import Definitions.hex_0e.hex_f2.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsIntBilinFormOfScaledForm
import Definitions.hex_82.hex_8e.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ScaledFormCongrModNOfUnitCongr
import Definitions.hex_10.hex_fd.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsPrimeToPMultipleInRangeOfBilinForm
import Definitions.hex_8e.hex_55.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsLatticeLiftCongrModCoprime
import Definitions.hex_64.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeVectorEqNsmulOfAdelicNsmul
import Definitions.hex_44.hex_b4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_WitMain
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open GlobalTheory GlobalTheory.PELU GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo
open scoped TensorProduct
open UpperTheory UpperTheory.Gal UpperTheory.Gal.W2 UpperTheory.Gal.W2.Wit UpperTheory.Gal.W2.Wit.Sys
variable {p : ℕ} [Fact p.Prime] {D : Datum p} (X : Sys D)

theorem UpperTheory.Gal.W2.Wit.Sys.r_nsmul (n : ℕ) (w : VQ D) : X.r (n • w) = n • X.r w := by sorry
