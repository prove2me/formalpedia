-- Prove2me | Theorems.hex_dc.hex_62.Thm_UpperTheory_V_Af_CuspFin_sliceOp
-- name    : UpperTheory.V.Af.CuspFin.sliceOp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:35:43.319984+00:00
-- url     : https://prove2.me/theorems/dc6249e0-9450-52aa-8061-6267b10e451b
-- title:
--   Cusp Fin: slice Op
-- statement:
--   The Cusp Fin construction uses the slice Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CuspidalFiniteness/TypePoly.lean#L65-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CuspidalFiniteness/TypePoly.lean#L65-L95

import Definitions.hex_04.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_CuspSemisimpleReal
import Definitions.hex_be.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_RepNewform
import Definitions.hex_8e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RTwist
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
import Definitions.hex_5a.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CasimirScalarOfCapelliDeterminantEigenvalue
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_d6.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CuspidalFiniteness_TypePoly
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep UpperTheory.V
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.CuspFin

theorem UpperTheory.V.Af.CuspFin.sliceOp : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (a : ℕ) (X : TR.Lie F a), (∀ i j, X j i = -X i j) → (∃ D : Module.End ℂ (TR.Kinf F a → ℂ), ∀ (φ : TR.Sm F a) (g : GA F a), D (fun k => (TR.cptRep F a k φ).1 g) = fun k => (TR.cptRep F a k (TR.lie F a X φ)).1 g) ∧ ∀ (V : Submodule ℂ (TR.Kinf F a → ℂ)), FiniteDimensional ℂ V → (∀ f ∈ V, ∀ k' : TR.Kinf F a, (fun k => f (k * k')) ∈ V) → ∀ (φ : TR.Sm F a) (g : GA F a), (fun k => (TR.cptRep F a k φ).1 g) ∈ V → (fun k => (TR.cptRep F a k (TR.lie F a X φ)).1 g) ∈ V := by sorry
