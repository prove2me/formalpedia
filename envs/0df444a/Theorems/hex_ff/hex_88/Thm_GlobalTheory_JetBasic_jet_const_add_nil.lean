-- Prove2me | Theorems.hex_ff.hex_88.Thm_GlobalTheory_JetBasic_jet_const_add_nil
-- name    : GlobalTheory.JetBasic.jet_const_add_nil
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T13:24:37.289526+00:00
-- url     : https://prove2.me/theorems/ff88fc5f-9d53-5897-887b-2c5807cac151
-- title:
--   Jet Basic: jet const add nil
-- statement:
--   The Jet Basic construction uses the jet const add nil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JetLocalTruncKerSqAugment.lean#L22-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JetLocalTruncKerSqAugment.lean#L22-L30

import Mathlib
import Definitions.hex_16.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulCoeEqZero
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_c8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetLocalTruncKerSqAugment
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory Formalism.L2.Pj GlobalTheory.Serre GlobalTheory.RayEv GlobalTheory.ExpUniqCh0
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.JetBasic
open MvPolynomial
variable {S : Type} [Field S] {ρ : Type}

theorem GlobalTheory.JetBasic.jet_const_add_nil (m : ℕ) (x : Jet S ρ m) :
    ∃ c : S, ∃ n : Jet S ρ m, IsNilpotent n ∧ x = algebraMap S (Jet S ρ m) c + n := by sorry
