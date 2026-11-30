-- Prove2me | Theorems.hex_f9.hex_2a.Thm_Formalism_L2_PairingIndexBounds_Ent_MiddleFrameLemmas_scal
-- name    : Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas.scal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:38:06.416324+00:00
-- url     : https://prove2.me/theorems/f92a931d-e17b-500e-835b-cd8bf76949be
-- title:
--   Middle Frame Lemmas: scal
-- statement:
--   The Middle Frame Lemmas construction uses the scal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/ProdItePow.lean#L483-L497
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/ProdItePow.lean#L483-L497

import Definitions.hex_0a.hex_42.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_NumericalIdentityScalar
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
import Definitions.hex_78.hex_2f.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_CoefficientProductHolds
import Definitions.hex_79.hex_4d.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_ShapeEvenHolds
import Definitions.hex_9b.hex_43.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_HighestVectorFullHolds
import Definitions.hex_9b.hex_eb.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_ProdItePow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_50.hex_88.Thm_Formalism_InvariantFactorPaths_G7_C2_scal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.G.Model.TS
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
open Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc] [CharZero Kc]
omit [Algebra (K0 p) Kc] [CharZero Kc]

theorem Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas.scal (j : ℕ) (b : BX X) (γ γi : Matrix (Fin (NJ X j)) (Fin (NJ X j)) X.G.Kf)
    (γ' : Matrix (Fin (NJ X (j + 1))) (Fin (NJ X (j + 1))) X.G.Kf) (h : γ * γi = 1) (i0 : X.Pl → ℕ) (q : Kc) :
    algebraMap X.G.Kf Kc (aS X j b γ γi) *
        (if IsOddPos b.2 then (γ'.map (algebraMap X.G.Kf Kc) * DgX X Kc j i0 b.1).det ^ (cX X j b) else q) =
      if IsOddPos b.2 then (algebraMap X.G.Kf Kc γ.det) ^ (-(cX X j b : ℤ)) *
        (algebraMap X.G.Kf Kc (γ' * DgX X X.G.Kf j i0 b.1).det) ^ (cX X j b)
      else (algebraMap X.G.Kf Kc γ.det) ^ (eX X j b) * q := by sorry
