-- Prove2me | Theorems.hex_e5.hex_5f.Thm_GlobalTheory_WhitCols_partialCoeff_uu
-- name    : GlobalTheory.WhitCols.partialCoeff_uu
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:37:29.231226+00:00
-- url     : https://prove2.me/theorems/e55f08d1-d1fa-568e-83f5-71ff0071567d
-- title:
--   Whit Cols: partial Coeff uu
-- statement:
--   The Whit Cols construction uses the partial Coeff uu property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GlobalWhittakerCoeffEqIteratedColumnTransform.lean#L134-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GlobalWhittakerCoeffEqIteratedColumnTransform.lean#L134-L162

import Mathlib
import Definitions.hex_4a.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WtOfLastRowOfDetPow
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqColGenMulBlkU
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_e4.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPsiLocNeOne
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_d2.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SetIntegralFundamentalDomainEqMassMulAverage
import Definitions.hex_e6.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageMapLatticeEquiv
import Definitions.hex_c6.hex_18.Def_GroundTheory_AutomorphicForms_FourierWhittaker
import Definitions.hex_9c.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GlobalWhittakerCoeffEqIteratedColumnTransform
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GlobalTheory.CuspRep GlobalTheory.RSJ GlobalTheory.MirTower GlobalTheory.CuspGeneric Formalism.L2.Host
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.WhitCols
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.WhitCols.partialCoeff_uu {n : ℕ} {f : GA E n → ℂ}
    (hf : ∀ γ ∈ mirU E n 0, ∀ g, f (ratGL E n γ * g) = f g) :
    ∀ (m j : ℕ), n - j = m → ∀ (hj : j ≤ n) (h : GL (Fin j) E), IsUU (h : Matrix (Fin j) (Fin j) E) → ∀ g,
      partialCoeff f j (AdelicGLn.diagonal E n (blockGL hj h) * g) = partialCoeff f j g := by sorry
