-- Prove2me | Theorems.hex_fb.hex_6e.Thm_Formalism_L2_KerInert_QuadraticBaseChangeGL3_support_trDY
-- name    : Formalism.L2.KerInert.QuadraticBaseChangeGL3.support_trDY
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:10:16.400527+00:00
-- url     : https://prove2.me/theorems/fb6ee66b-155a-5bac-a019-937386039b00
-- title:
--   Quadratic Base Change GL3: support tr DY
-- statement:
--   The Quadratic Base Change GL3 construction uses the support tr DY property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/QuadraticBaseChangeGL3.lean#L38-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/QuadraticBaseChangeGL3.lean#L38-L50

import Definitions.hex_e0.hex_ad.Def_Formalism_LocalToGlobal_InertKernelTheory_DelPolOfTies
import Definitions.hex_13.hex_a5.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_QuadraticBaseChangeGL3
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.QuadraticBaseChangeGL3
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.KerInert.K2 Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelSeries
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc] (j : ℕ)

theorem Formalism.L2.KerInert.QuadraticBaseChangeGL3.support_trDY (D : D7) {N N' : ℕ} {ι : ℂ →+* Kc} (e : GL3Theta.Idx D N N' → X.ZA j)
    (Φ₀ : MvPolynomial (GL3Theta.FrV D N') ℂ →ₛₗ[ι] XspC (X.Pj (j + 1)) Kc)
    (R : MvPolynomial (GL3Theta.Idx D N N') (MvPolynomial (GL3Theta.FrV D N') ℂ)) [DecidableEq (X.ZA j →₀ ℕ)] :
    (trDY X Kc j D e Φ₀ R).support ⊆ R.support.image (fun α => α.mapDomain e) := by sorry
