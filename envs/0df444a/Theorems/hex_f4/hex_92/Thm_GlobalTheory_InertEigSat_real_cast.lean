-- Prove2me | Theorems.hex_f4.hex_92.Thm_GlobalTheory_InertEigSat_real_cast
-- name    : GlobalTheory.InertEigSat.real_cast
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T02:18:14.684059+00:00
-- url     : https://prove2.me/theorems/f4925ca4-d6ef-54a0-9429-c5b526ecb57c
-- title:
--   Inert Eig Sat: real cast
-- statement:
--   The Inert Eig Sat construction uses the real cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThetaEigenCompatibilityNinth.lean#L63-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThetaEigenCompatibilityNinth.lean#L63-L70

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUniqueVec
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_5e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoOneOfSummable
import Definitions.hex_25.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaEigenCompatibilitySecond
import Definitions.hex_cc.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValMulVecLe
import Definitions.hex_af.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaEigenCompatibilityNinth
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.InertEigSat
open Formalism.IndefR Formalism.IndefR.Links

theorem GlobalTheory.InertEigSat.real_cast {D : D7} {cf : CharFrame D} {nch : NChoice D} {tp : TupTied D cf nch}
    {X : GlobalTheory.NJoin.RealAt D cf nch tp} {M : MtFam D} {rep : D.what₂.FT → NG.FinTyp D.host.E D.R.r}
    (A : GlobalTheory.NJoin.Agree X M rep) {μ : D.what₂.Tup} (hμ : Formalism.IndefR.RecTie.Used0 D μ) (j : Fin D.R.m) (k : ℕ)
    (hk : j.1 + 1 = k) (p1 : 1 ≤ k) (p2 : k ≤ D.R.m) :
    ∃ e : (X.R.cV j).W ≃ₗ[ℂ] (M μ k p1 p2).wt.W, ∀ (x : D.what₂.Mt μ (j.1 + 1)) h,
      (M μ k p1 p2).real (hk ▸ x) h = e (X.fn hμ j x ((A.PV j).ψ ((A.a j)⁻¹ * h))) := by sorry
