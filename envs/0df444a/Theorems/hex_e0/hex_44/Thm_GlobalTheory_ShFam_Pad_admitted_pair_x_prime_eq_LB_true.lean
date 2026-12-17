-- Prove2me | Theorems.hex_e0.hex_44.Thm_GlobalTheory_ShFam_Pad_admitted_pair_x_prime_eq_LB_true
-- name    : GlobalTheory.ShFam.Pad.admitted.pair_x_prime_eq_LB_true
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T17:56:15.948581+00:00
-- url     : https://prove2.me/theorems/e0448b88-294b-5248-860a-2894dc469d8b
-- title:
--   admitted: pair x prime eq LB true
-- statement:
--   The admitted construction uses the pair x prime eq LB true property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/AdmissibleRepresentationFactorisation.lean#L82-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/AdmissibleRepresentationFactorisation.lean#L82-L82

import Mathlib
import Definitions.hex_f4.hex_66.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsChartOfMaximal
import Definitions.hex_3a.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LetterConjugation
import Definitions.hex_90.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NatCastMemNonunitsOfInduces
import Definitions.hex_28.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentFamilyOfUniqueLiftPrime
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.LocM
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory.ShFam.Pad.admitted
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
  (z : admitted Y i₀)
variable (hp : p.Prime) (hW : (p : ℂ) ∈ W.nonunits)
variable (d : ℕ) {r : ℕ} {st : Fin r → ((E →+* ℂ) × ℕ) ⊕ ℕ} {x : Fin r → Letter Dw}
  (h : ∀ i, letterOf Dw (st i) = some (x i))

theorem GlobalTheory.ShFam.Pad.admitted.pair_x_prime_eq_LB_true (i : Fin r) : (z.stepPair hp hW d h).x' i = z.stepLB true (st i) := by sorry
