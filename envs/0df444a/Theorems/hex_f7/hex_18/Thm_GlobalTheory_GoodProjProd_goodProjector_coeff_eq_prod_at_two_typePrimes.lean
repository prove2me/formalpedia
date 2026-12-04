-- Prove2me | Theorems.hex_f7.hex_18.Thm_GlobalTheory_GoodProjProd_goodProjector_coeff_eq_prod_at_two_typePrimes
-- name    : GlobalTheory.GoodProjProd.goodProjector_coeff_eq_prod_at_two_typePrimes
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:43:29.175677+00:00
-- url     : https://prove2.me/theorems/f7187ddd-c396-5444-a1c4-e1d2e8f088ee
-- title:
--   Good Proj Prod: good Projector coeff eq prod at two type Primes
-- statement:
--   The Good Proj Prod construction uses the good Projector coeff eq prod at two type Primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GoodProjectorCoeffEqProdAtTwoTypePrimes.lean#L71-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GoodProjectorCoeffEqProdAtTwoTypePrimes.lean#L71-L107

import Mathlib
import Definitions.hex_99.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FactTypePrime
import Definitions.hex_7c.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodProjectorCoeffEqProdAtTwoTypePrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Datum (InfFam)
open GlobalTheory.DefFree GlobalTheory.DefLift Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.GoodProjProd
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.GoodProjProd.goodProjector_coeff_eq_prod_at_two_typePrimes : ∀ (D : D7) (τ : ∀ k : Fin 2, (ZMod (D.host.g k))[X] → GlobalTheory.BadShare.GG (D.host.g k) D.R.r → ℂ), (∀ k, ∀ f ∈ GlobalTheory.BadShare.sqSet (D.host.g k) D.R.r, ∀ x, (D.ntypes.eSer k f).coeff x = GlobalTheory.BadShare.zc (τ k f) x) → ∀ γ : G0g D.nd, D.ntypes.e0.coeff γ = GlobalTheory.BadShare.eGood (fun _ => τ 0) (D.nd.chiT 0) (fun v => γ ⟨0, v⟩) * GlobalTheory.BadShare.eGood (fun _ => τ 1) (D.nd.chiT 1) (fun v => γ ⟨1, v⟩) := by sorry
