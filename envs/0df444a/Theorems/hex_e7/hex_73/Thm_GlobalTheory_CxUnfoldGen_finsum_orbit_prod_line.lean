-- Prove2me | Theorems.hex_e7.hex_73.Thm_GlobalTheory_CxUnfoldGen_finsum_orbit_prod_line
-- name    : GlobalTheory.CxUnfoldGen.finsum_orbit_prod_line
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:29:19.07114+00:00
-- url     : https://prove2.me/theorems/e7735de3-f17f-51de-8718-415f2fba810c
-- title:
--   Cx Unfold Gen: finsum orbit prod line
-- statement:
--   The Cx Unfold Gen construction uses the finsum orbit prod line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugacyClassPartEqWeightMulKottwitzPointSum.lean#L38-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugacyClassPartEqWeightMulKottwitzPointSum.lean#L38-L114

import Mathlib
import Definitions.hex_5b.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinpolyIrreducibleNatDegreeOfRankOne
import Definitions.hex_ae.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToVInjective
import Definitions.hex_98.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumDoubleCosetEqFinsumOrbit
import Definitions.hex_99.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixLineConjIff
import Definitions.hex_f7.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianPositivityInvariant
import Definitions.hex_5e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugacyClassPartEqWeightMulKottwitzPointSum
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.CxUnfoldGen
open GlobalTheory.CxUnfold
variable {Γ : Type} [Group Γ]

theorem GlobalTheory.CxUnfoldGen.finsum_orbit_prod_line {U P : Type} [MulAction Γ U] [MulAction Γ P] (Z : Subgroup Γ) (l₀ : P)
    (hl₀ : ∀ ζ ∈ Z, ζ • l₀ = l₀) (F : U × P → ℂ) (c : U → ℂ) (hF0 : ∀ u l, l ≠ l₀ → F (u, l) = 0)
    (hF1 : ∀ u, F (u, l₀) = c u) (hc : ∀ ζ ∈ Z, ∀ u, c (ζ • u) = c u) :
    ∑ᶠ o : MulAction.orbitRel.Quotient Z (U × P),
        ((Nat.card (MulAction.stabilizer Γ (Quotient.out o) ⊓ Z : Subgroup Γ) : ℕ) : ℂ)⁻¹ * F (Quotient.out o) =
      ∑ᶠ o : MulAction.orbitRel.Quotient Z U,
        ((Nat.card (MulAction.stabilizer Γ (Quotient.out o) ⊓ Z : Subgroup Γ) : ℕ) : ℂ)⁻¹ * c (Quotient.out o) := by sorry
