-- Prove2me | Theorems.hex_dd.hex_54.Thm_GlobalTheory_CentreTarget_mulVec_eq_smul
-- name    : GlobalTheory.CentreTarget.mulVec_eq_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T00:24:03.359488+00:00
-- url     : https://prove2.me/theorems/dd546925-bcb4-52f1-b444-4997044cca7f
-- title:
--   Centre Target: mul Vec eq smul
-- statement:
--   The Centre Target construction uses the mul Vec eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RealCentreActsByCharacterOnIsotypicSlices.lean#L23-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RealCentreActsByCharacterOnIsotypicSlices.lean#L23-L62

import Mathlib
import Definitions.hex_37.hex_53.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValLast
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_0e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ApplyAddInfRat
import Definitions.hex_b4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_84.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PureTensorLIntertwine
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_9c.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RealCentreActsByCharacterOnIsotypicSlices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CentreTarget
variable {R : Type} [CommRing R] {n : ℕ}

theorem GlobalTheory.CentreTarget.mulVec_eq_smul (σ : R →+* R) (J : Matrix (Fin n) (Fin n) R) (hJ : ∀ i j, σ (J i j) = J j i)
    (b : Matrix (Fin n) (Fin n) R) (hb : ∀ g : GL (Fin n) R, g ∈ Formalism.UG.UJ σ J → g.1 * b = b * g.1)
    (h2 : IsUnit (2 : R)) (v : Fin n → R) (hv : ∀ i, σ (v i) = v i) (hq : IsUnit ((v ᵥ* J) ⬝ᵥ v)) :
    ∃ c : R, b *ᵥ v = c • v := by sorry
