-- Prove2me | Theorems.hex_fc.hex_1b.Thm_GlobalTheory_ShFam_HodgeSeq_emb_eq
-- name    : GlobalTheory.ShFam.HodgeSeq.emb_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:29:26.660212+00:00
-- url     : https://prove2.me/theorems/fc1b99e6-4007-5b14-9039-218cc2da050d
-- title:
--   Hodge Seq: emb eq
-- statement:
--   The Hodge Seq construction uses the emb eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodLinearAlgebraHodgeSequenceExact.lean#L118-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodLinearAlgebraHodgeSequenceExact.lean#L118-L151

import Mathlib
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_b3.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFrPtOfEigFrame
import Definitions.hex_ec.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExponentialDerivativeAtZeroIsTangent
import Definitions.hex_a5.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsCombAtIffIsDerivAt0
import Definitions.hex_3b.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsEigAtIffOfIsDerivAt0
import Definitions.hex_99.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodLinearAlgebraHodgeSequenceExact
import Theorems.hex_af.hex_aa.Thm_GlobalTheory_CompRat_FixedConst_emb_eq
import Theorems.hex_ec.hex_c8.Thm_GlobalTheory_Degen_FormOnto_Rel_form
import Theorems.hex_4a.hex_60.Thm_GlobalTheory_Degen_FormalEmb_Rel_form
import Theorems.hex_64.hex_c5.Thm_GlobalTheory_FormCorr_Rel_form
import Theorems.hex_b0.hex_21.Thm_GlobalTheory_Unif_PolyStep_Rel_form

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open scoped Matrix CategoryTheory.Obj Topology
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.HodgeSeq
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
variable {m : (E →+* ℂ) → ℕ} {r : (E →+* ℂ) → (E →+* ℂ)}

theorem GlobalTheory.ShFam.HodgeSeq.emb_eq (hr : Function.Injective r) (hc : ∀ φ, r (conjEmb φ) = conjEmb (r φ)) (Di : Datum H)
    (Q : Di.La →+ ((Σ φ, Fin (m φ)) → ℂ)) (B : (Σ φ, Fin (m φ)) → (Σ φ, Fin (m φ)) → ℂ)
    (hQ : ∀ (a : 𝓞 E) v z, Q (a • v) z = r z.1 (a : E) * Q v z) (hs : Submodule.span ℝ (Set.range Q) = ⊤)
    (hB : ∀ x y, (form B (Q x) (Q y)).im = Di.EF x y) {x y : Di.La} {h : E}
    (hh : ∀ a : 𝓞 E, ((Di.EF (a • x) y : ℤ) : ℚ) = Algebra.trace ℚ E ((a : E) * h)) (τ : E →+* ℂ) :
    r τ h * (2 * Complex.I) = part B (Q x) (Q y) τ - starRingEnd ℂ (part B (Q x) (Q y) (conjEmb τ)) := by sorry
